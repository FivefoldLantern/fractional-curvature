/-! Exact, nonnegative integer arithmetic for the three cutoff certificates.
Each column is written in base 2^192. Checks use the kernel's natural-number
operations. A shift by u makes coefficients of the Gram factor nonnegative. -/
namespace FractionalCurvature.Arith
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

def N : Nat := 300
def D : Nat := 10000000000000000000
def U : Nat := 10000000000000000000000000
def err : Nat := 40000000000000000000000000000
def delta : Nat := 1000*err
def radix : Nat := 2^192

def check (f : Nat → Bool) : Nat → Bool
  | 0 => true
  | n+1 => check f n && f n

def total (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n+1 => total f n + f n

def pack (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n+1 => pack f n + (f n <<< (192*n))

def digit (z i : Nat) := (z >>> (192*i)) % radix

abbrev Row := Nat → Nat

def gram (C : Row) (i k : Nat) := digit (C k) i

def r (f : Row) (i j : Nat) := f (i+1) + f (j+1) - f ((i-j)+(j-i))
def lhs (f s : Row) (i j : Nat) := r f i j ^ 2 + U*(s i+s j)+err
def rhs (f : Row) (lo i j : Nat) := lo*r f i j + N*U*U + (if i=j then delta else 0)
def innerRow (C : Row) (i : Nat) := total (fun k => gram C i k * C k) N
def lpack (f s : Row) (i : Nat) := pack (lhs f s i) N
def rpack (f C : Row) (lo i : Nat) := pack (rhs f lo i) N + innerRow C i

def small (z : Nat) := check (fun j => decide (digit z j ≤ 2*err)) N

def validRow (f s C : Row) (lo i : Nat) :=
  let l := lpack f s i
  let h := rpack f C lo i
  decide (h ≤ l) && small (l-h) &&
    (total (gram C i) N == s i) &&
    check (fun k => decide (gram C i k ≤ 2*U)) N

def toRow (v : Array Nat) : Row := fun i => v[i]?.getD 0

def validGram (f s C : Row) (lo : Nat) :=
  check (fun i => validRow f s C lo i && decide (C i < radix^N)) N

def powers (p : Nat) (f : Row) := check (fun i =>
  decide ((f i)^100 ≤ i^p * D^100) && decide (i^p * D^100 < (f i+1)^100) &&
  decide (f i ≤ U) && decide (f (i-1) ≤ f i)) (N+1)

def trialTerm (f v signs : Row) (hi i j : Nat) (left : Bool) :=
  let z := r f i j
  let good := (signs i == signs j)
  (if good == left then z*z else hi*z) * v i * v j

def trialSum (f v signs : Row) (hi : Nat) (left : Bool) :=
  total (fun i => total (fun j => trialTerm f v signs hi i j left) N) N

def upperOK (f v signs : Row) (hi : Nat) :=
  decide (trialSum f v signs hi true + err * (total v N)^2 < trialSum f v signs hi false)

end FractionalCurvature.Arith
