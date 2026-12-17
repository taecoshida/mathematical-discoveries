import Std
set_option maxHeartbeats 4000000
set_option maxRecDepth 10000
namespace ITB1


theorem dyadicBudgetImpossible
    (v m a b : Nat) (hv : v ≤ 10) (hm : 6 ≤ m)
    (hs : a + b = m) (hab : b ≤ a) (hea : m + a ≤ v)
    (hthree : a = 3 → m + a < v ∧ ∃ x y : Nat,
      x + y = a ∧ m + a + x ≤ v ∧ m + a + y ≤ v)
    (hfour : a = 4 → m + a = v → b % 2 = 1) : False := by
  have hm6 : m = 6 := by omega
  have hac : a = 3 ∨ a = 4 := by omega
  rcases hac with ha | ha
  · obtain ⟨ht, x, y, hxy, hx, hy⟩ := hthree ha
    omega
  · have hv10 : m + a = v := by omega
    have hodd := hfour ha hv10
    omega

theorem triadicBudgetImpossible
    (v m a b c : Nat) (hv : v ≤ 5) (hm : 4 ≤ m)
    (hmt : m < v) (hs : a + b + c = m)
    (ha : m + a ≤ v) (hb : m + b ≤ v) (hc : m + c ≤ v) : False := by
  omega

def fVal (A : List Int) (C r : Int) : Int :=
  (A.map (fun a => r - a)).prod - C

def dVal (A : List Int) (r : Int) : Int :=
  ((List.range A.length).map (fun i =>
    (((A.take i ++ A.drop (i+1)).map (fun a => r-a)).prod))).sum

def rootCert (p : Nat) (A : List Int) (C : Int) (rd : Int × Nat) : Bool :=
  let (r,d) := rd
  (fVal A C r % Int.ofNat (p^(2*d+1)) == 0) &&
  (dVal A r % Int.ofNat (p^d) == 0) &&
  (dVal A r % Int.ofNat (p^(d+1)) != 0)

def separated (p : Nat) : List (Int × Nat) → Bool
  | [] => true
  | a :: xs =>
    (xs.all (fun b => (a.1-b.1) % Int.ofNat (p^(min a.2 b.2+1)) != 0)) &&
    separated p xs

def allCerts (p : Nat) (A : List Int) (C : Int) (rs : List (Int × Nat)) : Bool :=
  (A.length == 11) && (rs.length == 11) &&
  (rs.all (rootCert p A C)) && separated p rs

def localA2 : List Int := [0, 1, 2, 11, 12, 14, 16, 18, 19, 37, 39]
def localR2 : List (Int × Nat) := [(1, 5), (7, 6), (27, 7), (35, 7), (37, 5), (60, 7), (254, 7), (330, 9), (456, 9), (474, 9), (792, 9)]
theorem localCert2 : allCerts 2 localA2 2048 localR2 = true := by decide +kernel

def localA3 : List Int := [0, 7, 13, 21, 34, 35, 37, 48, 54, 77, 107]
def localR3 : List (Int × Nat) := [(23, 2), (25, 4), (57, 4), (62, 3), (64, 3), (67, 3), (80, 3), (90, 4), (97, 4), (99, 4), (120, 4)]
theorem localCert3 : allCerts 3 localA3 729 localR3 = true := by decide +kernel

def localA5 : List Int := [43, 53, 55, 59, 76, 91, 147, 150, 164, 176, 192]
def localR5 : List (Int × Nat) := [(0, 1), (3, 1), (5, 1), (9, 1), (14, 1), (17, 1), (18, 1), (22, 1), (96, 2), (236, 3), (386, 3)]
theorem localCert5 : allCerts 5 localA5 125 localR5 = true := by decide +kernel

def localA7 : List Int := [28, 38, 54, 57, 76, 113, 116, 129, 139, 175, 177]
def localR7 : List (Int × Nat) := [(0, 1), (1, 1), (2, 0), (4, 0), (5, 0), (6, 1), (7, 1), (13, 1), (22, 1), (24, 1), (45, 1)]
theorem localCert7 : allCerts 7 localA7 49 localR7 = true := by decide +kernel

#print axioms dyadicBudgetImpossible
#print axioms triadicBudgetImpossible
#print axioms localCert2
#print axioms localCert3
#print axioms localCert5
#print axioms localCert7
-- The value used by the checker obeys the product rule at every integer.
-- This identifies the omission sum with the recursively defined derivative.
def prodDiff (r : Int) : List Int → Int
  | [] => 0
  | a :: xs => (xs.map (fun x => r-x)).prod + (r-a)*prodDiff r xs

theorem multiplySum (c : Int) (f : Nat → Int) (is : List Nat) :
    (is.map (fun i => c * f i)).sum = c*(is.map f).sum := by
  induction is with
  | nil => simp
  | cons i xs ih => simp only [List.map_cons, List.sum_cons, ih, Int.mul_add]

theorem omission_eq_prodDiff (A : List Int) (r : Int) :
    dVal A r = prodDiff r A := by
  induction A with
  | nil => rfl
  | cons a xs ih =>
    rw [prodDiff, ← ih]
    unfold dVal
    rw [List.length_cons, List.range_succ_eq_map]
    simp only [List.map_cons, List.map_map, Function.comp_def, List.sum_cons,
      List.take_zero, List.nil_append, List.drop_succ_cons, List.drop_zero,
      List.take_succ_cons, List.cons_append, List.prod_cons]
    congr 1
    apply multiplySum

-- Reduced coefficient identities when m=4 or 8. Inputs are residues modulo four.
-- f = S^m - a S^(m-1), g = (S-1)^m - b(S-1)^(m-1).
-- u=w has been forced by the top coefficient; compare after division by u.
-- Constant of f-g is -(1+b). Its linear coefficient is m+(m-1)*b.
def terminalTest (m a b l : Nat) : Bool :=
  (a % 2 == 0 && b % 2 == 0 &&
   a % 4 == (m+b) % 4 &&
   (m*(m-1)/2 + (m-1)*b) % 4 == 0 &&
   (m + (m-1)*b) % 4 == (2*l*(1+b)) % 4 &&
   (m != 8 || (70 + 35*b) % 4 == 0))

theorem modFourFilter :
    ∀ m : Fin 2, ∀ a b : Fin 4, ∀ l : Fin 2,
      terminalTest (4+4*m.val) a.val b.val l.val = true →
      m.val = 0 ∧ a.val = 2 ∧ b.val = 2 ∧ l.val = 1 := by decide +kernel

-- For n = phi(p^(K-e)), this Bezout identity supplies the exponent
-- inverse even for a noncyclic unit group via Euler's theorem.
theorem elevenUnitInverse (n : Nat) (h : n % 11 ≠ 0) :
    ∃ k j : Nat, 11*k = 1+n*j := by
  have H : n % 11 = 1 ∨ n % 11 = 2 ∨ n % 11 = 3 ∨ n % 11 = 4 ∨ n % 11 = 5 ∨ n % 11 = 6 ∨ n % 11 = 7 ∨ n % 11 = 8 ∨ n % 11 = 9 ∨ n % 11 = 10 := by omega
  rcases H with h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10
  · exact ⟨(n/11)*10+1, 10, by omega⟩
  · exact ⟨(n/11)*5+1, 5, by omega⟩
  · exact ⟨(n/11)*7+2, 7, by omega⟩
  · exact ⟨(n/11)*8+3, 8, by omega⟩
  · exact ⟨(n/11)*2+1, 2, by omega⟩
  · exact ⟨(n/11)*9+5, 9, by omega⟩
  · exact ⟨(n/11)*3+2, 3, by omega⟩
  · exact ⟨(n/11)*4+3, 4, by omega⟩
  · exact ⟨(n/11)*6+5, 6, by omega⟩
  · exact ⟨(n/11)*1+1, 1, by omega⟩

theorem liftingExponent (e D d b t : Nat) (he : b+t < e)
    (hD : D ≤ b) (hd : d ≤ t) :
    (e-D)+D = e ∧ d < e-D := by omega

theorem precisionTransfer (e d K w : Nat)
    (hK : e < K) (hd : 2*d < K) (hw : 2*d < w) :
    0 < K-e ∧ d < K ∧ 2*d < min K w := by omega

theorem primeProduct :
   2^11*3^6*5^3*7^2*11*13*17*19 = (422378820864000 : Nat) := by decide +kernel

#print axioms omission_eq_prodDiff
#print axioms modFourFilter
#print axioms elevenUnitInverse
#print axioms liftingExponent
#print axioms precisionTransfer
#print axioms primeProduct
end ITB1
