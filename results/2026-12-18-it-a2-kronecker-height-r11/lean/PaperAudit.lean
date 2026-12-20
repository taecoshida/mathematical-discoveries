import ClosedForm

/- An independent statement layer for the two manuscript theorems. -/
set_option autoImplicit false
namespace PaperAudit
open SquareHeight SquareHeight.Mixed SquareHeight.Mixed.RatioTwo

def sparse {m n : Nat} (A : Mat m n) : Prop :=
  Binary A ∧ ∀ r, fs (fun j => A r j) ≤ 3

theorem family_sparse (H : Nat) : sparse (family H) := by
  refine ⟨family_binary H, ?_⟩
  intro r
  have hp (a b : Col H) : fs (pair a b) = 2 := by
    simpa using (dot_pair a b (fun _ => 1))
  have ht (a b c : Col H) : fs (triple a b c) = 3 := by
    simpa using (dot_triple a b c (fun _ => 1))
  unfold family
  split
  · unfold firstRow
    rw [hp]
    decide
  · unfold secondRow
    split
    · rw [ht]
      decide
    · rw [hp]
      decide

def Exceptional (H J : Nat) : Prop :=
  ∃ L : Nat, J = 2*L ∧ J ≤ 2*H ∧
    ((L % 2 = 1 ∧ 4*H ≤ 5*L) ∨ (3 ∣ L ∧ H = L))

open Classical in
noncomputable def formula (H J : Nat) : Nat :=
  if H = 1 then 1
  else if Exceptional H J then min H (J/2) - 1 else min H (J/2)

theorem eq_formula (H J : Nat) : optimalHeight H J = formula H J := by
  have iffE : Exceptional H J ↔ J % 2 = 0 ∧ J ≤ 2*H ∧ evenGap H (J/2) := by
    unfold Exceptional evenGap
    constructor
    · rintro ⟨L,he,hj,h⟩
      omega
    · intro h
      exact ⟨J/2, by omega, by omega, by omega⟩
  unfold optimalHeight formula simpleUpper
  split
  · simp_all
  · by_cases good : J % 2 = 0 ∧ J ≤ 2*H
    · rw [ite_eq_left good, Nat.min_eq_right (show J/2 ≤ H by omega)]
      unfold evenValue
      by_cases h : evenGap H (J/2)
      · rw [ite_eq_left h, ite_eq_left (iffE.mpr ⟨good.1, good.2, h⟩)]
      · have hn : ¬ Exceptional H J := fun he => h (iffE.mp he).2.2
        rw [ite_eq_right h, ite_eq_right hn]
    · have hn : ¬ Exceptional H J := fun he => good ⟨(iffE.mp he).1,(iffE.mp he).2.1⟩
      rw [ite_eq_right good, ite_eq_right hn]

def Realized (H J d : Nat) : Prop :=
  ∃ m n p q : Nat, ∃ A : Mat m n, ∃ B : Mat p q,
    IsHeight (ker A) H ∧ IsHeight (ker B) J ∧ IsHeight (mixKer A B) d

theorem main (H J : Nat) (hh : 1 ≤ H) (hj : H ≤ J) :
    sparse (family H) ∧ sparse (family J) ∧
    IsHeight (ker (family H)) H ∧ IsHeight (ker (family J)) J ∧
    IsHeight (mixKer (family H) (family J)) (formula H J) ∧
    Realized H J (formula H J) ∧
    ∀ d, Realized H J d → d ≤ formula H J := by
  rw [← eq_formula]
  obtain ⟨_,_,hA,hB,hC,hub⟩ := exact_universal_maximum H J hh hj
  refine ⟨family_sparse H, family_sparse J, hA,hB,hC,
    ⟨_,_,_,_,family H,family J,hA,hB,hC⟩,?_⟩
  rintro d ⟨m,n,p,q,A,B,ha,hb,hd⟩
  obtain ⟨e,he,hle⟩ := hub m n p q A B ha hb
  rw [height_unique hd he]
  exact hle

theorem square (H K : Nat) (hh : 2 ≤ H) :
    (∃ m n : Nat, ∃ A : Mat m n, IsHeight (ker A) H ∧ IsHeight (mixKer A A) K)
    ↔ 1 ≤ K ∧ K ≤ H/2 := by
  constructor
  · rintro ⟨m,n,A,ha,hk⟩
    rw [mix_square] at hk
    exact ⟨height_positive hk, hk.2 _ (small_witness A ha hh)⟩
  · intro h
    obtain ⟨A,_,ha,hk⟩ := (Spectrum.spectrum H K hh).mpr h
    exact ⟨_,_,A,ha,hk⟩

end PaperAudit
#print axioms PaperAudit.family_sparse
#print axioms PaperAudit.eq_formula
#print axioms PaperAudit.main
#print axioms PaperAudit.square
