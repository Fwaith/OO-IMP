module Main where

import Data.Char (isAlpha, isAlphaNum, isDigit, isSpace)
import Data.List (isPrefixOf)
import System.Environment (getArgs)
import System.Exit (exitFailure)

type Number = Integer

newtype Loc = Loc Integer deriving (Eq, Show)

data AExp
  = ANum Number
  | AVar String
  | APlus AExp AExp
  | ASub AExp AExp
  | AMult AExp AExp
  | AField AExp String
  deriving (Eq, Show)

data BExp
  = BTrue
  | BFalse
  | BEq AExp AExp
  | BLeq AExp AExp
  | BNot BExp
  | BAnd BExp BExp
  | BOr BExp BExp
  deriving (Eq, Show)

data Com
  = CSkip
  | CAssign String AExp
  | CSeq Com Com
  | CIf BExp Com Com
  | CWhile BExp Com
  | CLet String AExp Com
  | CNewAssign String String
  | CFieldAssign AExp String AExp
  | CCall AExp String [AExp]
  deriving (Eq, Show)

infixr 1 `CSeq`

data Method = Method
  { mname :: String,
    mparams :: [String],
    mbody :: Com
  }
  deriving (Eq, Show)

data Class = Class
  { cname :: String,
    cparent :: Maybe String,
    cfields :: [(String, Number)],
    cmethods :: [Method]
  }
  deriving (Eq, Show)

data Prog = Prog [Class] Com
  deriving (Eq, Show)

type Store = [(Loc, Number)]

type Heap = [(Number, Object)]

type Env = [(String, Loc)]

data Object = Object
  { objClass :: String,
    objFields :: [(String, Number)]
  }
  deriving (Eq, Show)

data State = State
  { store :: Store,
    heap :: Heap,
    nextLoc :: Integer,
    nextRef :: Number
  }

lookupStore :: Loc -> Store -> Number
lookupStore _ [] = 0
lookupStore l ((l', n) : s) = if l == l' then n else lookupStore l s

updateStore :: Loc -> Number -> Store -> Store
updateStore l n s = (l, n) : filter ((/= l) . fst) s

lookupHeap :: Number -> Heap -> Maybe Object
lookupHeap _ [] = Nothing
lookupHeap r ((r', o) : h) = if r == r' then Just o else lookupHeap r h

updateHeap :: Number -> Object -> Heap -> Heap
updateHeap r o h = (r, o) : filter ((/= r) . fst) h

lookupClass :: String -> [Class] -> Class
lookupClass cn cs = case [c | c <- cs, cname c == cn] of
  (c : _) -> c
  [] -> error ("Unknown class: " ++ cn)

findMethodIn :: [Class] -> Class -> String -> Maybe Method
findMethodIn cls c m =
  case [md | md <- cmethods c, mname md == m] of
    (md : _) -> Just md
    [] -> case cparent c of
      Nothing -> Nothing
      Just pn -> findMethodIn cls (lookupClass pn cls) m

initFields :: [Class] -> Class -> [(String, Number)]
initFields cls c =
  case cparent c of
    Nothing -> cfields c
    Just pn ->
      let p = lookupClass pn cls
          ownNames = map fst (cfields c)
          inherited =
            filter
              (\(f, _) -> f `notElem` ownNames)
              (initFields cls p)
       in cfields c ++ inherited

updateField :: String -> Number -> [(String, Number)] -> [(String, Number)]
updateField f n fs = (f, n) : filter ((/= f) . fst) fs

evalAExp :: Env -> State -> AExp -> Number
evalAExp _ _ (ANum n) = n
evalAExp env st (AVar x) =
  case lookup x env of
    Nothing -> error ("Unbound variable: " ++ x)
    Just l -> lookupStore l (store st)
evalAExp env st (APlus a b) = evalAExp env st a + evalAExp env st b
evalAExp env st (ASub a b) = evalAExp env st a - evalAExp env st b
evalAExp env st (AMult a b) = evalAExp env st a * evalAExp env st b
evalAExp env st (AField e f) =
  let r = evalAExp env st e
   in case lookupHeap r (heap st) of
        Nothing -> error ("No object at address " ++ show r)
        Just o -> case lookup f (objFields o) of
          Nothing -> error ("No field " ++ f ++ " in " ++ objClass o)
          Just n -> n

evalBExp :: Env -> State -> BExp -> Bool
evalBExp _ _ BTrue = True
evalBExp _ _ BFalse = False
evalBExp env st (BEq a b) = evalAExp env st a == evalAExp env st b
evalBExp env st (BLeq a b) = evalAExp env st a <= evalAExp env st b
evalBExp env st (BNot b) = not (evalBExp env st b)
evalBExp env st (BAnd b1 b2) = evalBExp env st b1 && evalBExp env st b2
evalBExp env st (BOr b1 b2) = evalBExp env st b1 || evalBExp env st b2

execCom :: [Class] -> Env -> Com -> State -> State
execCom _ _ CSkip s = s
execCom _ env (CAssign x a) s =
  case lookup x env of
    Nothing -> error ("Assignment to unbound variable: " ++ x)
    Just l -> s {store = updateStore l (evalAExp env s a) (store s)}
execCom cls env (CSeq c1 c2) s = execCom cls env c2 (execCom cls env c1 s)
execCom cls env (CIf b c1 c2) s =
  if evalBExp env s b then execCom cls env c1 s else execCom cls env c2 s
execCom cls env w@(CWhile b c) s =
  if evalBExp env s b then execCom cls env w (execCom cls env c s) else s
execCom cls env (CLet x a c) s =
  let n = evalAExp env s a
      l = Loc (nextLoc s)
      s' =
        s
          { store = updateStore l n (store s),
            nextLoc = nextLoc s + 1
          }
   in execCom cls ((x, l) : env) c s'
execCom cls env (CNewAssign x cn) s =
  let r = nextRef s
      c = lookupClass cn cls
      o = Object cn (initFields cls c)
      s1 = s {heap = updateHeap r o (heap s), nextRef = r + 1}
   in case lookup x env of
        Nothing -> error ("Assignment to unbound variable: " ++ x)
        Just l -> s1 {store = updateStore l r (store s1)}
execCom _ env (CFieldAssign e f a) s =
  let r = evalAExp env s e
      n = evalAExp env s a
   in case lookupHeap r (heap s) of
        Nothing -> error ("No object at address " ++ show r)
        Just o ->
          let o' = o {objFields = updateField f n (objFields o)}
           in s {heap = updateHeap r o' (heap s)}
execCom cls env (CCall e m args) s =
  let r = evalAExp env s e
      ns = map (evalAExp env s) args
   in case lookupHeap r (heap s) of
        Nothing -> error ("No object at address " ++ show r)
        Just o ->
          let c = lookupClass (objClass o) cls
           in case findMethodIn cls c m of
                Nothing -> error ("No method " ++ m ++ " in class " ++ objClass o)
                Just (Method _ ps body) ->
                  let k = length ps
                      selfL = Loc (nextLoc s)
                      parLs = [Loc (nextLoc s + 1 + fromIntegral i) | i <- [0 .. k - 1]]
                      env' = ("self", selfL) : zip ps parLs
                      store' =
                        foldr
                          (\(l, v) st' -> updateStore l v st')
                          (updateStore selfL r (store s))
                          (zip parLs ns)
                      s' =
                        s
                          { store = store',
                            nextLoc = nextLoc s + 1 + fromIntegral k
                          }
                   in execCom cls env' body s'

initialEnv :: [Number] -> (Env, Store, Integer)
initialEnv ns =
  let k = max (length ns) 9
      vars = ["x" ++ show i | i <- [0 .. k]]
      locs = [Loc i | i <- [0 .. fromIntegral k]]
      vals = take (k + 1) (ns ++ repeat 0)
   in (zip vars locs, zip locs vals, fromIntegral (k + 1))

runProg :: Prog -> [Number] -> Number
runProg (Prog cls mainCom) inputs =
  let (env0, store0, nextL0) = initialEnv inputs
      s0 = State store0 [] nextL0 0
      s1 = execCom cls env0 mainCom s0
   in case lookup "x0" env0 of
        Just l -> lookupStore l (store s1)
        Nothing -> error "internal: x0 unbound"

data Token
  = TNum Number
  | TId String
  | TSym String
  deriving (Eq, Show)

keywords :: [String]
keywords =
  [ "class",
    "extends",
    "method",
    "var",
    "new",
    "if",
    "then",
    "else",
    "while",
    "do",
    "skip",
    "true",
    "false"
  ]

lexer :: String -> [Token]
lexer [] = []
lexer (c : cs)
  | isSpace c = lexer cs
  | isDigit c =
      let (ds, rest) = span isDigit (c : cs)
       in TNum (read ds) : lexer rest
  | isAlpha c =
      let (xs, rest) = span isAlphaNum (c : cs)
       in TId xs : lexer rest
  | otherwise = case matchSym (c : cs) of
      Just (s, rest) -> TSym s : lexer rest
      Nothing -> error ("Unexpected character: " ++ [c])

matchSym :: String -> Maybe (String, String)
matchSym s =
  go
    [ ":=",
      "<=",
      "&&",
      "||",
      "=",
      "+",
      "-",
      "*",
      "(",
      ")",
      "!",
      ";",
      "{",
      "}",
      ",",
      ".",
      "<"
    ]
  where
    go [] = Nothing
    go (t : ts)
      | t `isPrefixOf` s = Just (t, drop (length t) s)
      | otherwise = go ts

newtype P a = P {runP :: [Token] -> Either String (a, [Token])}

instance Functor P where
  fmap f p = P $ \ts -> case runP p ts of
    Left e -> Left e
    Right (a, ts') -> Right (f a, ts')

instance Applicative P where
  pure a = P $ \ts -> Right (a, ts)
  pf <*> pa = P $ \ts -> case runP pf ts of
    Left e -> Left e
    Right (f, ts') -> case runP pa ts' of
      Left e -> Left e
      Right (a, ts'') -> Right (f a, ts'')

instance Monad P where
  p >>= f = P $ \ts -> case runP p ts of
    Left e -> Left e
    Right (a, ts') -> runP (f a) ts'

failP :: String -> P a
failP msg = P $ \_ -> Left msg

peek :: P [Token]
peek = P $ \ts -> Right (ts, ts)

consume :: P Token
consume = P $ \ts -> case ts of
  (t : rest) -> Right (t, rest)
  [] -> Left "Unexpected end of input"

expectSym :: String -> P ()
expectSym s = P $ \ts -> case ts of
  (TSym s' : rest) | s == s' -> Right ((), rest)
  _ -> Left ("Expected '" ++ s ++ "', got " ++ show ts)

expectId :: String -> P ()
expectId s = P $ \ts -> case ts of
  (TId s' : rest) | s == s' -> Right ((), rest)
  _ -> Left ("Expected '" ++ s ++ "', got " ++ show ts)

try :: P a -> P a -> P a
try p q = P $ \ts -> case runP p ts of
  Left _ -> runP q ts
  Right r -> Right r

many :: P a -> P [a]
many p = P $ \ts -> case runP p ts of
  Left _ -> Right ([], ts)
  Right (a, ts') -> case runP (many p) ts' of
    Left e -> Left e
    Right (as, ts'') -> Right (a : as, ts'')

ident :: P String
ident = do
  t <- consume
  case t of
    TId x | x `notElem` keywords -> return x
    _ -> failP ("Expected identifier, got " ++ show t)

num :: P Number
num = do
  t <- consume
  case t of
    TNum n -> return n
    _ -> failP ("Expected number, got " ++ show t)

aexp :: P AExp
aexp = term >>= goAdd
  where
    goAdd acc = do
      ts <- peek
      case ts of
        (TSym "+" : _) -> expectSym "+" >> term >>= goAdd . APlus acc
        (TSym "-" : _) -> expectSym "-" >> term >>= goAdd . ASub acc
        _ -> return acc

term :: P AExp
term = postfix >>= goMul
  where
    goMul acc = do
      ts <- peek
      case ts of
        (TSym "*" : _) -> expectSym "*" >> postfix >>= goMul . AMult acc
        _ -> return acc

postfix :: P AExp
postfix = primary >>= go
  where
    go acc = do
      ts <- peek
      case ts of
        (TSym "." : _) -> do
          expectSym "."
          f <- ident
          go (AField acc f)
        _ -> return acc

primary :: P AExp
primary = do
  t <- consume
  case t of
    TNum n -> return (ANum n)
    TId x | x `notElem` keywords -> return (AVar x)
    TSym "(" -> aexp >>= \a -> expectSym ")" >> return a
    _ -> failP ("Expected expression, got " ++ show t)

bexp :: P BExp
bexp = bterm >>= go
  where
    go acc = do
      ts <- peek
      case ts of
        (TSym "||" : _) -> expectSym "||" >> bterm >>= go . BOr acc
        _ -> return acc

bterm :: P BExp
bterm = bconj >>= go
  where
    go acc = do
      ts <- peek
      case ts of
        (TSym "&&" : _) -> expectSym "&&" >> bconj >>= go . BAnd acc
        _ -> return acc

bconj :: P BExp
bconj = try boolAtom comparison
  where
    boolAtom = do
      ts <- peek
      case ts of
        (TId "true" : _) -> consume >> return BTrue
        (TId "false" : _) -> consume >> return BFalse
        (TSym "!" : _) -> expectSym "!" >> (BNot <$> bconj)
        (TSym "(" : _) -> do
          expectSym "("; b <- bexp; expectSym ")"; return b
        _ -> failP "not a boolean atom"
    comparison = do
      a1 <- aexp
      op <- consume
      case op of
        TSym "=" -> BEq a1 <$> aexp
        TSym "<=" -> BLeq a1 <$> aexp
        TSym "<" -> do a2 <- aexp; return (BNot (BLeq a2 a1))
        _ -> failP "Expected comparison operator"

com :: P Com
com = do
  c <- comAtom
  ts <- peek
  case ts of
    (TSym ";" : _) -> expectSym ";" >> com >>= \c' -> return (CSeq c c')
    _ -> return c

comAtom :: P Com
comAtom = do
  ts <- peek
  case ts of
    (TId "skip" : _) -> consume >> return CSkip
    (TId "if" : _) -> do
      consume
      b <- bexp
      expectId "then"
      c1 <- comAtom
      expectId "else"
      c2 <- comAtom
      return (CIf b c1 c2)
    (TId "while" : _) -> do
      consume
      b <- bexp
      expectId "do"
      c <- comAtom
      return (CWhile b c)
    (TId "var" : _) -> do
      consume
      x <- ident
      expectSym "="
      a <- aexp
      expectSym ";"
      c <- com
      return (CLet x a c)
    (TSym "(" : _) -> do
      expectSym "("; c <- com; expectSym ")"; return c
    _ -> do
      e <- postfix
      ts' <- peek
      case (e, ts') of
        (AField recv name, TSym "(" : _) -> do
          expectSym "("
          args <- optionalArgs
          expectSym ")"
          return (CCall recv name args)
        (_, TSym ":=" : _) -> do
          expectSym ":="
          case e of
            AVar x -> do
              r <- rhsExp
              return (either (CNewAssign x) (CAssign x) r)
            AField recv f -> do
              a <- aexp
              return (CFieldAssign recv f a)
            _ -> failP "Left of := must be a variable or field access"
        _ -> failP ("Expected := or ( after expression, got " ++ show ts')

rhsExp :: P (Either String AExp)
rhsExp = do
  ts <- peek
  case ts of
    (TId "new" : _) -> do
      consume; c <- ident; return (Left c)
    _ -> do
      a <- aexp; return (Right a)

optionalArgs :: P [AExp]
optionalArgs = do
  ts <- peek
  case ts of
    (TSym ")" : _) -> return []
    _ -> do a <- aexp; as <- sepByComma aexp; return (a : as)

sepByComma :: P a -> P [a]
sepByComma p = do
  x <- p
  ts <- peek
  case ts of
    (TSym "," : _) -> do
      expectSym ","
      xs <- sepByComma p
      return (x : xs)
    _ -> return [x]

fieldDecl :: P (String, Number)
fieldDecl = do
  ts <- peek
  case ts of
    (TId "method" : _) -> failP "not a field"
    _ -> do
      f <- ident
      expectSym "="
      n <- num
      expectSym ";"
      return (f, n)

methodDecl :: P Method
methodDecl = do
  expectId "method"
  m <- ident
  expectSym "("
  ps <- optionalParams
  expectSym ")"
  expectSym "{"
  c <- com
  expectSym "}"
  return (Method m ps c)

optionalParams :: P [String]
optionalParams = do
  ts <- peek
  case ts of
    (TSym ")" : _) -> return []
    _ -> do x <- ident; xs <- sepByComma ident; return (x : xs)

classDecl :: P Class
classDecl = do
  ts <- peek
  case ts of
    (TId "class" : _) -> do
      consume
      cn <- ident
      mp <- optionalExtends
      expectSym "{"
      fs <- many fieldDecl
      ms <- many methodDecl
      expectSym "}"
      return (Class cn mp fs ms)
    _ -> failP "not a class declaration"

optionalExtends :: P (Maybe String)
optionalExtends = do
  ts <- peek
  case ts of
    (TId "extends" : _) -> do
      consume
      pn <- ident
      return (Just pn)
    _ -> return Nothing

program :: P Prog
program = do
  cs <- many classDecl
  c <- com
  return (Prog cs c)

parseProg :: String -> Either String Prog
parseProg src = case runP program (lexer src) of
  Left e -> Left e
  Right (p, []) -> Right p
  Right (_, rest) -> Left ("Trailing input: " ++ show rest)

parseInput :: String -> Number
parseInput s = case reads s of
  [(n, "")] -> n
  _ -> error ("Invalid integer input: " ++ s)

main :: IO ()
main = do
  args <- getArgs
  case args of
    (filePath : inputArgs) -> do
      src <- readFile filePath
      let inputs = map parseInput inputArgs
      case parseProg src of
        Left err -> putStrLn ("PARSE ERROR: " ++ err) >> exitFailure
        Right p -> print (runProg p inputs)
    [] -> do
      putStrLn "Usage: runghc interpreter.hs <program.txt> [input1 input2 ...]"
      exitFailure
