module

@[expose] public section

/- The finite evaluator uses natural numbers exclusively.
   Each lane holds a height or distance in radix 64. -/
namespace Words.BS.Lift
set_option autoImplicit false

def radix : Nat := 22300745198530623141535718272648361505980416
def unitRow : Nat := 353980082516359097484693940835688277872705

def pole (j : Nat) : Nat :=
  (if j < 12 then (if j < 6 then (if j < 3 then (if j < 1 then 359598813984872733952552659747968712974400 else (if j < 2 then 713578896501231831427651951221636124381185 else 1067558979017590928298288332887988948435010)) else (if j < 4 then 1421539061533949986483298486886208181899395 else (if j < 5 then 1775519144050306568788230070123877617639620 else 2129499226566504694768133124686359999033605))) else (if j < 9 then (if j < 7 then 2483479309072561615946210344036870902268230 else (if j < 8 then 2837459390929581429807434109821207203303815 else 3191439431248226375390036847370368963600840)) else (if j < 10 then 3545416813110879751140893777868360116630025 else (if j < 11 then 3899224053790072657660019057091432404517450 else 4242142258727795533348318654719697323332235)))) else (if j < 18 then (if j < 15 then (if j < 13 then 3888162176211436435863774630280290621498060 else (if j < 14 then 3534182093695077338388675338806623210091275 else 3180202011178718241518038957140270386037450)) else (if j < 16 then 2826221928662359183333028803142051152573065 else (if j < 17 then 2472241846146002601028097219904381716832840 else 2118261763629804475048194165341899335438855))) else (if j < 21 then (if j < 19 then 1764281681123747553870116945991388432204230 else (if j < 20 then 1410301599266727740008893180207052131168645 else 1056321558948082794426290442657890370871620)) else (if j < 22 then 702344177085429418675433512159899217842435 else (if j < 23 then 348536936406236512156308232936826929955010 else 5618731468513636468008635308562011140225)))))

def lane (x i : Nat) := (x / (64^i)) % 64
def spun (x r : Nat) := (x*(radix+1) / (64^r)) % radix
def riseCode (x j : Nat) : Nat :=
  x + ((((lane x j + 32)*unitRow - pole j - x) &&& (32*unitRow)) / 16)

def rowVal (a : Nat) : Nat := a / radix
def rowH (a : Nat) : Nat := a % radix
def ticket (e j : Nat) : Nat := (e >>> (24*j)) % 16777216
def nextState (e : Nat) : Nat := e % 131072
def spin (e : Nat) : Nat := (e >>> 17) % 32
def grant (e : Nat) : Nat := e >>> 22

def stepValid (M : Nat → Nat) (x j e : Nat) : Bool :=
  decide (nextState e < 112720) && decide (spin e < 24) && decide (grant e ≤ 2) &&
    decide (spun (rowH (M (nextState e))) (spin e) + grant e*unitRow = riseCode x j)

def paid (M : Nat → Nat) (e : Nat) := 240000000 * grant e + rowVal (M (nextState e))

def events (M : Nat → Nat) (x E : Nat) : Nat → Bool × Nat
  | 0 => (true,0)
  | j+1 =>
    let prev := events M x E j
    let u := ticket E j
    (prev.1 && stepValid M x j u, prev.2 + paid M u)

def rowOK (M T : Nat → Nat) (i : Nat) : Bool :=
  let v := M i
  let x := rowH v
  let proof := events M x (T i) 24
  decide (rowVal v < 4294967296) &&
    decide ((x &&& (48*unitRow)) = 0) &&
    proof.1 && decide (24 * rowVal v + 1613228796 ≤ proof.2)

def scan (f : Nat → Bool) (lo : Nat) : Nat → Bool
  | 0 => true
  | j+1 => f (lo+j) && scan f lo j

end Words.BS.Lift
