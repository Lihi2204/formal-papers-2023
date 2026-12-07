module

public import Papers.arxiv_2307_00961.HigherCohomology

import Mathlib.Tactic.Abel

/-!
# Coboundary Square Expansion and Group A Cancellation

Internal helper module decomposing `δ (δ f)` for `ThreeHomLeibnizRep.tensorCoboundaryN` into
the 16 double sums `(O_a, I_b)` and proving that Group A `(O1, I1)` vanishes identically.
-/

public section

namespace Papers.arxiv_2307_00961

open scoped TensorProduct

universe u v w

namespace ThreeHomLeibnizRep.CoboundarySq
section FinSumHelpers

/-- Reindex `j.succAbove` to `Fin (n + 2)`. -/
lemma sum_fin_succAbove_eq {M : Type*} [AddCommMonoid M] {n : ℕ}
    (j : Fin (n + 2)) (G : Fin (n + 2) → M) (hG : G j = 0) :
    (∑ i : Fin (n + 1), G (j.succAbove i)) = ∑ k : Fin (n + 2), G k := by
  have himg : Finset.image j.succAbove Finset.univ = Finset.univ.erase j := by
    ext k
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_erase, ne_eq]
    constructor
    · rintro ⟨i, rfl⟩
      exact ⟨Fin.succAbove_ne j i, trivial⟩
    · rintro ⟨hk, -⟩
      exact Fin.exists_succAbove_eq hk
  rw [← Finset.sum_image (fun a _ b _ h ↦ Fin.succAbove_right_injective h), himg]
  have hadd := Finset.add_sum_erase Finset.univ G (Finset.mem_univ j)
  rw [hG, zero_add] at hadd
  exact hadd

private lemma neg_one_pow_succ_add_succ (a b : ℕ) :
    ((-1 : ℤ) ^ (a + 1)) * ((-1 : ℤ) ^ (b + 1)) = (-1 : ℤ) ^ (a + b) := by
  have : a + 1 + (b + 1) = a + b + 2 := by omega
  rw [← pow_add, this, pow_add]
  norm_num

private lemma neg_one_pow_succ_add_two (a b : ℕ) :
    ((-1 : ℤ) ^ (a + 1)) * ((-1 : ℤ) ^ (b + 2)) = -((-1 : ℤ) ^ (a + b)) := by
  have : a + 1 + (b + 2) = a + b + 3 := by omega
  rw [← pow_add, this, pow_add]
  norm_num

private lemma neg_one_pow_two_add_two (a b : ℕ) :
    ((-1 : ℤ) ^ (a + 2)) * ((-1 : ℤ) ^ (b + 2)) = (-1 : ℤ) ^ (a + b) := by
  have : a + 2 + (b + 2) = a + b + 4 := by omega
  rw [← pow_add, this, pow_add]
  norm_num

private lemma mul_zsmul_eq {M : Type*} [AddCommGroup M] (a b : ℤ) (x : M) :
    a • b • x = (a * b) • x :=
  (mul_smul a b x).symm

private lemma zsmul_neg_pow_add {M : Type*} [AddCommGroup M] (a b : ℕ) (x : M) :
    ((-1 : ℤ) ^ (a + 1)) • ((-1 : ℤ) ^ (b + 1)) • x = ((-1 : ℤ) ^ (a + b)) • x := by
  rw [mul_zsmul_eq, neg_one_pow_succ_add_succ]

/-- Sign relation for `Fin.pred`. -/
lemma neg_one_pow_pred_of_lt {n : ℕ} {a b : Fin (n + 2)} (hab : a < b) :
    ((-1 : ℤ) ^ (a.1 + (b.pred (Fin.ne_zero_of_lt hab)).1)) = -((-1 : ℤ) ^ (a.1 + b.1)) := by
  have h1 : a.1 + (b.pred (Fin.ne_zero_of_lt hab)).1 + 1 = a.1 + b.1 := by
    simp only [Fin.val_pred]
    have hb : 0 < b.1 := Nat.lt_of_le_of_lt (Nat.zero_le _) hab
    omega
  have h2 : (-1 : ℤ) ^ (a.1 + b.1) =
      (-1 : ℤ) ^ (a.1 + (b.pred (Fin.ne_zero_of_lt hab)).1) * (-1 : ℤ) := by
    rw [← h1, pow_add, pow_one]
  rw [h2]
  ring

/-- `succAbove` commutes with `castSucc`. -/
lemma succAbove_castSucc_eq {n : ℕ} (j : Fin (n + 1)) (i : Fin n) :
    (j.castSucc).succAbove i.castSucc = (j.succAbove i).castSucc := by
  by_cases h : i.castSucc < j
  · have h' : (i.castSucc).castSucc < j.castSucc := Fin.castSucc_lt_castSucc_iff.mpr h
    rw [Fin.succAbove_of_castSucc_lt _ _ h, Fin.succAbove_of_castSucc_lt _ _ h']
  · have hle : j ≤ i.castSucc := Fin.not_lt.mp h
    have hle' : j.castSucc ≤ (i.castSucc).castSucc := Fin.castSucc_le_castSucc_iff.mpr hle
    rw [Fin.succAbove_of_le_castSucc _ _ hle, Fin.succAbove_of_le_castSucc _ _ hle']
    rfl

/-- Involution identity for `succAbove` and `predAbove`. -/
lemma predAbove_of_succAbove_eq {m : ℕ} (i : Fin (m + 2)) (j : Fin (m + 1)) :
    (i.succAbove j).succAbove (j.predAbove i) = i := by
  by_cases h : j.castSucc < i
  · rw [Fin.succAbove_of_castSucc_lt _ _ h, Fin.predAbove_of_castSucc_lt _ _ h]
    have hle : j.castSucc ≤ (i.pred (Fin.ne_zero_of_lt h)).castSucc := by
      rw [Fin.le_def, Fin.val_castSucc, Fin.val_castSucc, Fin.val_pred]
      have : j.1 < i.1 := h
      omega
    rw [Fin.succAbove_of_le_castSucc _ _ hle]
    apply Fin.ext
    simp only [Fin.val_succ, Fin.val_pred]
    have : j.1 < i.1 := h
    omega
  · have hle : i ≤ j.castSucc := Fin.not_lt.mp h
    rw [Fin.succAbove_of_le_castSucc _ _ hle, Fin.predAbove_of_le_castSucc _ _ hle]
    have hne : i ≠ Fin.last (m + 1) := Fin.ne_of_lt (lt_of_le_of_lt hle (Fin.castSucc_lt_last j))
    have hlt : (i.castPred hne).castSucc < j.succ := by
      rw [Fin.lt_def, Fin.val_castSucc, Fin.coe_castPred, Fin.val_succ]
      have : i.1 ≤ j.1 := hle
      omega
    rw [Fin.succAbove_of_castSucc_lt _ _ hlt]
    exact Fin.castSucc_castPred i hne

/-- Reindex a double Fin sum by `(i, j) ↦ (i.succAbove j, j.predAbove i)`. -/
lemma sum_fin_swap_succAbove {M : Type*} [AddCommMonoid M] {n : ℕ}
    (F G : Fin (n + 2) → Fin (n + 1) → M)
    (hFG : ∀ i j, F (i.succAbove j) (j.predAbove i) = G i j) :
    (∑ i : Fin (n + 2), ∑ j : Fin (n + 1), F i j) =
      ∑ i : Fin (n + 2), ∑ j : Fin (n + 1), G i j := by
  rw [← Fintype.sum_prod_type', ← Fintype.sum_prod_type']
  refine Finset.sum_nbij'
    (fun p ↦ (p.1.succAbove p.2, p.2.predAbove p.1))
    (fun p ↦ (p.1.succAbove p.2, p.2.predAbove p.1)) ?_ ?_ ?_ ?_ ?_
  · intro _ _; exact Finset.mem_univ _
  · intro _ _; exact Finset.mem_univ _
  · intro p _; ext <;> simp [Fin.succAbove_succAbove_predAbove, Fin.predAbove_predAbove_succAbove]
  · intro p _; ext <;> simp [Fin.succAbove_succAbove_predAbove, Fin.predAbove_predAbove_succAbove]
  · intro p _
    dsimp only
    rw [← hFG, Fin.succAbove_succAbove_predAbove, Fin.predAbove_predAbove_succAbove]

end FinSumHelpers

section DeltaSquaredZero

variable {K : Type u} {L : Type v} {V : Type w} [CommRing K]
  [AddCommGroup L] [Module K L] [AddCommGroup V] [Module K V]
  {A : ThreeHomLeibnizAlgebra K L}

/-- Inner tuple for `tensorCoboundaryTerm1`. -/
noncomputable def q1 (A : ThreeHomLeibnizAlgebra K L) {n : ℕ}
    (j k : Fin (n + 2)) (hjk : j < k) (p : Fin (n + 2) → L ⊗[K] L) :
    Fin (n + 1) → L ⊗[K] L :=
  Function.update (fun i ↦ A.pairTwist (p (j.succAbove i)))
    (k.pred (Fin.ne_zero_of_lt hjk)) (A.pairBracket (p j) (p k))

/-- Unfolding lemma for `q1`. -/
lemma q1_eq (A : ThreeHomLeibnizAlgebra K L) {n : ℕ}
    (j k : Fin (n + 2)) (hjk : j < k) (p : Fin (n + 2) → L ⊗[K] L) :
    q1 A j k hjk p = Function.update (fun i ↦ A.pairTwist (p (j.succAbove i)))
      (k.pred (Fin.ne_zero_of_lt hjk)) (A.pairBracket (p j) (p k)) := by rfl

/-- Off-diagonal evaluation of `q1`. -/
lemma q1_apply_ne {n : ℕ} {j k : Fin (n + 2)} (hjk : j < k)
    (p : Fin (n + 2) → L ⊗[K] L) {i : Fin (n + 1)} (hi : i ≠ k.pred (Fin.ne_zero_of_lt hjk)) :
    q1 A j k hjk p i = A.pairTwist (p (j.succAbove i)) :=
  Function.update_of_ne hi _ _

/-- Diagonal evaluation of `q1`. -/
lemma q1_apply_self {n : ℕ} {j k : Fin (n + 2)} (hjk : j < k)
    (p : Fin (n + 2) → L ⊗[K] L) :
    q1 A j k hjk p (k.pred (Fin.ne_zero_of_lt hjk)) = A.pairBracket (p j) (p k) :=
  Function.update_self _ _ _

/-- Power step for `pairTwist`. -/
lemma pairTwist_pow_succ_apply (A : ThreeHomLeibnizAlgebra K L) (n : ℕ) (x : L ⊗[K] L) :
    A.pairTwist ((A.pairTwist ^ n) x) = (A.pairTwist ^ (n + 1)) x := by
  change (A.pairTwist * (A.pairTwist ^ n)) x = (A.pairTwist ^ (n + 1)) x
  rw [← pow_succ']

/-- Iterated `pairTwist` distributes over `pairBracket`. -/
lemma pairTwist_pow_pairBracket (A : ThreeHomLeibnizAlgebra K L) (n : ℕ)
    (x y : L ⊗[K] L) :
    (A.pairTwist ^ n) (A.pairBracket x y) =
      A.pairBracket ((A.pairTwist ^ n) x) ((A.pairTwist ^ n) y) := by
  induction n with
  | zero => rfl
  | succ k ih =>
    have hpow : ∀ w : L ⊗[K] L,
        (A.pairTwist ^ (k + 1)) w = A.pairTwist ((A.pairTwist ^ k) w) :=
      fun w ↦ (pairTwist_pow_succ_apply A k w).symm
    rw [hpow, hpow x, hpow y, ih, A.pairTwist_pairBracket]

/-! #### Expansion of `δ (δ f)` into 16 double terms `(O_a, I_b)` -/

/-- Double sum term of `δ ∘ δ`. -/
noncomputable def tO1I1 (M : ThreeHomLeibnizRep A V) {n : ℕ}
    (f : M.TensorCochainN n) (p : Fin (n + 2) → L ⊗[K] L) (z : L) : V :=
  ∑ j₁ : Fin (n + 2), ∑ k₁ : Fin (n + 2),
    if hjk₁ : j₁ < k₁ then
      ∑ j₂ : Fin (n + 1), ∑ k₂ : Fin (n + 1),
        if hjk₂ : j₂ < k₂ then
          ((-1 : ℤ) ^ (j₁.1 + j₂.1)) •
            f.1 (Function.update
                (fun i ↦ A.pairTwist (q1 A j₁ k₁ hjk₁ p (j₂.succAbove i)))
                (k₂.pred (Fin.ne_zero_of_lt hjk₂))
                (A.pairBracket (q1 A j₁ k₁ hjk₁ p j₂) (q1 A j₁ k₁ hjk₁ p k₂)))
              (A.twist (A.twist z))
        else 0
    else 0

/-- Double sum term of `δ ∘ δ`. -/
noncomputable def tO1I2 (M : ThreeHomLeibnizRep A V) {n : ℕ}
    (f : M.TensorCochainN n) (p : Fin (n + 2) → L ⊗[K] L) (z : L) : V :=
  ∑ j₁ : Fin (n + 2), ∑ k₁ : Fin (n + 2),
    if hjk₁ : j₁ < k₁ then
      ∑ j₂ : Fin (n + 1),
        ((-1 : ℤ) ^ (j₁.1 + j₂.1)) •
          f.1 (fun i ↦ A.pairTwist (q1 A j₁ k₁ hjk₁ p (j₂.succAbove i)))
            (A.pairAct (q1 A j₁ k₁ hjk₁ p j₂) (A.twist z))
    else 0

/-- Double sum term of `δ ∘ δ`. -/
noncomputable def tO1I3 (M : ThreeHomLeibnizRep A V) {n : ℕ}
    (f : M.TensorCochainN n) (p : Fin (n + 2) → L ⊗[K] L) (z : L) : V :=
  ∑ j₁ : Fin (n + 2), ∑ k₁ : Fin (n + 2),
    if hjk₁ : j₁ < k₁ then
      ∑ j₂ : Fin (n + 1),
        (-((-1 : ℤ) ^ (j₁.1 + j₂.1))) •
          M.pairL ((A.pairTwist ^ n) (q1 A j₁ k₁ hjk₁ p j₂))
            (f.1 (j₂.removeNth (q1 A j₁ k₁ hjk₁ p)) (A.twist z))
    else 0

/-- Double sum term of `δ ∘ δ`. -/
noncomputable def tO1I4 (M : ThreeHomLeibnizRep A V) {n : ℕ}
    (f : M.TensorCochainN n) (p : Fin (n + 2) → L ⊗[K] L) (z : L) : V :=
  ∑ j₁ : Fin (n + 2), ∑ k₁ : Fin (n + 2),
    if hjk₁ : j₁ < k₁ then
      ((-1 : ℤ) ^ (j₁.1 + 1 + (n + 2))) •
        M.pairMR n (q1 A j₁ k₁ hjk₁ p (Fin.last n))
          (f.1 (fun i : Fin n ↦ q1 A j₁ k₁ hjk₁ p i.castSucc)) (A.twist z)
    else 0

/-- Double sum term of `δ ∘ δ`. -/
noncomputable def tO2I1 (M : ThreeHomLeibnizRep A V) {n : ℕ}
    (f : M.TensorCochainN n) (p : Fin (n + 2) → L ⊗[K] L) (z : L) : V :=
  ∑ j₁ : Fin (n + 2),
    ∑ j₂ : Fin (n + 1), ∑ k₂ : Fin (n + 1),
      if hjk₂ : j₂ < k₂ then
        ((-1 : ℤ) ^ (j₁.1 + j₂.1)) •
          f.1 (Function.update
              (fun i ↦ A.pairTwist (A.pairTwist (p (j₁.succAbove (j₂.succAbove i)))))
              (k₂.pred (Fin.ne_zero_of_lt hjk₂))
              (A.pairBracket (A.pairTwist (p (j₁.succAbove j₂)))
                (A.pairTwist (p (j₁.succAbove k₂)))))
            (A.twist (A.pairAct (p j₁) z))
      else 0

/-- Double sum term of `δ ∘ δ`. -/
noncomputable def tO2I2 (M : ThreeHomLeibnizRep A V) {n : ℕ}
    (f : M.TensorCochainN n) (p : Fin (n + 2) → L ⊗[K] L) (z : L) : V :=
  ∑ j₁ : Fin (n + 2), ∑ j₂ : Fin (n + 1),
    ((-1 : ℤ) ^ (j₁.1 + j₂.1)) •
      f.1 (fun i ↦ A.pairTwist (A.pairTwist (p (j₁.succAbove (j₂.succAbove i)))))
        (A.pairAct (A.pairTwist (p (j₁.succAbove j₂))) (A.pairAct (p j₁) z))

/-- Double sum term of `δ ∘ δ`. -/
noncomputable def tO2I3 (M : ThreeHomLeibnizRep A V) {n : ℕ}
    (f : M.TensorCochainN n) (p : Fin (n + 2) → L ⊗[K] L) (z : L) : V :=
  ∑ j₁ : Fin (n + 2), ∑ j₂ : Fin (n + 1),
    (-((-1 : ℤ) ^ (j₁.1 + j₂.1))) •
      M.pairL ((A.pairTwist ^ n) (A.pairTwist (p (j₁.succAbove j₂))))
        (f.1 (fun i ↦ A.pairTwist (p (j₁.succAbove (j₂.succAbove i)))) (A.pairAct (p j₁) z))

/-- Double sum term of `δ ∘ δ`. -/
noncomputable def tO2I4 (M : ThreeHomLeibnizRep A V) {n : ℕ}
    (f : M.TensorCochainN n) (p : Fin (n + 2) → L ⊗[K] L) (z : L) : V :=
  ∑ j₁ : Fin (n + 2),
    ((-1 : ℤ) ^ (j₁.1 + 1 + (n + 2))) •
      M.pairMR n (A.pairTwist (p (j₁.succAbove (Fin.last n))))
        (f.1 (fun i : Fin n ↦ A.pairTwist (p (j₁.succAbove i.castSucc)))) (A.pairAct (p j₁) z)

/-- Double sum term of `δ ∘ δ`. -/
noncomputable def tO3I1 (M : ThreeHomLeibnizRep A V) {n : ℕ}
    (f : M.TensorCochainN n) (p : Fin (n + 2) → L ⊗[K] L) (z : L) : V :=
  ∑ j₁ : Fin (n + 2),
    ∑ j₂ : Fin (n + 1), ∑ k₂ : Fin (n + 1),
      if hjk₂ : j₂ < k₂ then
        (-((-1 : ℤ) ^ (j₁.1 + j₂.1))) •
          M.pairL ((A.pairTwist ^ (n + 1)) (p j₁))
            (f.1 (Function.update
                (fun i ↦ A.pairTwist (p (j₁.succAbove (j₂.succAbove i))))
                (k₂.pred (Fin.ne_zero_of_lt hjk₂))
                (A.pairBracket (p (j₁.succAbove j₂)) (p (j₁.succAbove k₂)))) (A.twist z))
      else 0

/-- Double sum term of `δ ∘ δ`. -/
noncomputable def tO3I2 (M : ThreeHomLeibnizRep A V) {n : ℕ}
    (f : M.TensorCochainN n) (p : Fin (n + 2) → L ⊗[K] L) (z : L) : V :=
  ∑ j₁ : Fin (n + 2), ∑ j₂ : Fin (n + 1),
    (-((-1 : ℤ) ^ (j₁.1 + j₂.1))) •
      M.pairL ((A.pairTwist ^ (n + 1)) (p j₁))
        (f.1 (fun i ↦ A.pairTwist (p (j₁.succAbove (j₂.succAbove i))))
          (A.pairAct (p (j₁.succAbove j₂)) z))

/-- Double sum term of `δ ∘ δ`. -/
noncomputable def tO3I3 (M : ThreeHomLeibnizRep A V) {n : ℕ}
    (f : M.TensorCochainN n) (p : Fin (n + 2) → L ⊗[K] L) (z : L) : V :=
  ∑ j₁ : Fin (n + 2), ∑ j₂ : Fin (n + 1),
    ((-1 : ℤ) ^ (j₁.1 + j₂.1)) •
      M.pairL ((A.pairTwist ^ (n + 1)) (p j₁))
        (M.pairL ((A.pairTwist ^ n) (p (j₁.succAbove j₂)))
          (f.1 (j₂.removeNth (j₁.removeNth p)) z))

/-- Double sum term of `δ ∘ δ`. -/
noncomputable def tO3I4 (M : ThreeHomLeibnizRep A V) {n : ℕ}
    (f : M.TensorCochainN n) (p : Fin (n + 2) → L ⊗[K] L) (z : L) : V :=
  ∑ j₁ : Fin (n + 2),
    ((-1 : ℤ) ^ (j₁.1 + 2 + (n + 2))) •
      M.pairL ((A.pairTwist ^ (n + 1)) (p j₁))
        (M.pairMR n (p (j₁.succAbove (Fin.last n)))
          (f.1 (fun i : Fin n ↦ p (j₁.succAbove i.castSucc))) z)

/-- Double sum term of `δ ∘ δ`. -/
noncomputable def tO4I1 (M : ThreeHomLeibnizRep A V) {n : ℕ}
    (f : M.TensorCochainN n) (p : Fin (n + 2) → L ⊗[K] L) (z : L) : V :=
  ∑ j₂ : Fin (n + 1), ∑ k₂ : Fin (n + 1),
    if hjk₂ : j₂ < k₂ then
      ((-1 : ℤ) ^ (n + 3 + (j₂.1 + 1))) •
        M.pairMR (n + 1) (p (Fin.last (n + 1)))
          ((f.1 (Function.update
              (fun i ↦ A.pairTwist (p (j₂.succAbove i).castSucc))
              (k₂.pred (Fin.ne_zero_of_lt hjk₂))
              (A.pairBracket (p j₂.castSucc) (p k₂.castSucc)))).comp A.twist) z
    else 0

/-- Double sum term of `δ ∘ δ`. -/
noncomputable def tO4I2 (M : ThreeHomLeibnizRep A V) {n : ℕ}
    (f : M.TensorCochainN n) (p : Fin (n + 2) → L ⊗[K] L) (z : L) : V :=
  ∑ j₂ : Fin (n + 1),
    ((-1 : ℤ) ^ (n + 3 + (j₂.1 + 1))) •
      M.pairMR (n + 1) (p (Fin.last (n + 1)))
        ((f.1 (fun i ↦ A.pairTwist (p (j₂.succAbove i).castSucc))).comp
          (A.pairAct (p j₂.castSucc))) z

/-- Double sum term of `δ ∘ δ`. -/
noncomputable def tO4I3 (M : ThreeHomLeibnizRep A V) {n : ℕ}
    (f : M.TensorCochainN n) (p : Fin (n + 2) → L ⊗[K] L) (z : L) : V :=
  ∑ j₂ : Fin (n + 1),
    ((-1 : ℤ) ^ (n + 3 + (j₂.1 + 2))) •
      M.pairMR (n + 1) (p (Fin.last (n + 1)))
        ((M.pairL ((A.pairTwist ^ n) (p j₂.castSucc))).comp
          (f.1 (j₂.removeNth (fun i : Fin (n + 1) ↦ p i.castSucc)))) z

/-- Double sum term of `δ ∘ δ`. -/
noncomputable def tO4I4 (M : ThreeHomLeibnizRep A V) {n : ℕ}
    (f : M.TensorCochainN n) (p : Fin (n + 2) → L ⊗[K] L) (z : L) : V :=
  ((-1 : ℤ) ^ (n + 3 + (n + 2))) •
    M.pairMR (n + 1) (p (Fin.last (n + 1)))
      (M.pairMR n (p (Fin.last n).castSucc) (f.1 (fun i : Fin n ↦ p i.castSucc.castSucc))) z

/-- Unfolding lemma for `tO1I1`. -/
lemma tO1I1_eq (M : ThreeHomLeibnizRep A V) {n : ℕ}
    (f : M.TensorCochainN n) (p : Fin (n + 2) → L ⊗[K] L) (z : L) :
    tO1I1 M f p z =
      ∑ j₁ : Fin (n + 2), ∑ k₁ : Fin (n + 2),
        if hjk₁ : j₁ < k₁ then
          ∑ j₂ : Fin (n + 1), ∑ k₂ : Fin (n + 1),
            if hjk₂ : j₂ < k₂ then
              ((-1 : ℤ) ^ (j₁.1 + j₂.1)) •
                f.1 (Function.update
                    (fun i ↦ A.pairTwist (q1 A j₁ k₁ hjk₁ p (j₂.succAbove i)))
                    (k₂.pred (Fin.ne_zero_of_lt hjk₂))
                    (A.pairBracket (q1 A j₁ k₁ hjk₁ p j₂) (q1 A j₁ k₁ hjk₁ p k₂)))
                  (A.twist (A.twist z))
            else 0
        else 0 := by rfl

/-- Unfolding lemma for `tO1I2`. -/
lemma tO1I2_eq (M : ThreeHomLeibnizRep A V) {n : ℕ}
    (f : M.TensorCochainN n) (p : Fin (n + 2) → L ⊗[K] L) (z : L) :
    tO1I2 M f p z =
      ∑ j₁ : Fin (n + 2), ∑ k₁ : Fin (n + 2),
        if hjk₁ : j₁ < k₁ then
          ∑ j₂ : Fin (n + 1),
            ((-1 : ℤ) ^ (j₁.1 + j₂.1)) •
              f.1 (fun i ↦ A.pairTwist (q1 A j₁ k₁ hjk₁ p (j₂.succAbove i)))
                (A.pairAct (q1 A j₁ k₁ hjk₁ p j₂) (A.twist z))
        else 0 := by rfl

/-- Unfolding lemma for `tO1I3`. -/
lemma tO1I3_eq (M : ThreeHomLeibnizRep A V) {n : ℕ}
    (f : M.TensorCochainN n) (p : Fin (n + 2) → L ⊗[K] L) (z : L) :
    tO1I3 M f p z =
      ∑ j₁ : Fin (n + 2), ∑ k₁ : Fin (n + 2),
        if hjk₁ : j₁ < k₁ then
          ∑ j₂ : Fin (n + 1),
            (-((-1 : ℤ) ^ (j₁.1 + j₂.1))) •
              M.pairL ((A.pairTwist ^ n) (q1 A j₁ k₁ hjk₁ p j₂))
                (f.1 (j₂.removeNth (q1 A j₁ k₁ hjk₁ p)) (A.twist z))
        else 0 := by rfl

/-- Unfolding lemma for `tO1I4`. -/
lemma tO1I4_eq (M : ThreeHomLeibnizRep A V) {n : ℕ}
    (f : M.TensorCochainN n) (p : Fin (n + 2) → L ⊗[K] L) (z : L) :
    tO1I4 M f p z =
      ∑ j₁ : Fin (n + 2), ∑ k₁ : Fin (n + 2),
        if hjk₁ : j₁ < k₁ then
          ((-1 : ℤ) ^ (j₁.1 + 1 + (n + 2))) •
            M.pairMR n (q1 A j₁ k₁ hjk₁ p (Fin.last n))
              (f.1 (fun i : Fin n ↦ q1 A j₁ k₁ hjk₁ p i.castSucc)) (A.twist z)
        else 0 := by rfl

/-- Unfolding lemma for `tO2I1`. -/
lemma tO2I1_eq (M : ThreeHomLeibnizRep A V) {n : ℕ}
    (f : M.TensorCochainN n) (p : Fin (n + 2) → L ⊗[K] L) (z : L) :
    tO2I1 M f p z =
      ∑ j₁ : Fin (n + 2),
        ∑ j₂ : Fin (n + 1), ∑ k₂ : Fin (n + 1),
          if hjk₂ : j₂ < k₂ then
            ((-1 : ℤ) ^ (j₁.1 + j₂.1)) •
              f.1 (Function.update
                  (fun i ↦ A.pairTwist (A.pairTwist (p (j₁.succAbove (j₂.succAbove i)))))
                  (k₂.pred (Fin.ne_zero_of_lt hjk₂))
                  (A.pairBracket (A.pairTwist (p (j₁.succAbove j₂)))
                    (A.pairTwist (p (j₁.succAbove k₂)))))
                (A.twist (A.pairAct (p j₁) z))
          else 0 := by rfl

/-- Unfolding lemma for `tO2I2`. -/
lemma tO2I2_eq (M : ThreeHomLeibnizRep A V) {n : ℕ}
    (f : M.TensorCochainN n) (p : Fin (n + 2) → L ⊗[K] L) (z : L) :
    tO2I2 M f p z =
      ∑ j₁ : Fin (n + 2), ∑ j₂ : Fin (n + 1),
        ((-1 : ℤ) ^ (j₁.1 + j₂.1)) •
          f.1 (fun i ↦ A.pairTwist (A.pairTwist (p (j₁.succAbove (j₂.succAbove i)))))
            (A.pairAct (A.pairTwist (p (j₁.succAbove j₂))) (A.pairAct (p j₁) z)) := by rfl

/-- Unfolding lemma for `tO2I3`. -/
lemma tO2I3_eq (M : ThreeHomLeibnizRep A V) {n : ℕ}
    (f : M.TensorCochainN n) (p : Fin (n + 2) → L ⊗[K] L) (z : L) :
    tO2I3 M f p z =
      ∑ j₁ : Fin (n + 2), ∑ j₂ : Fin (n + 1),
        (-((-1 : ℤ) ^ (j₁.1 + j₂.1))) •
          M.pairL ((A.pairTwist ^ n) (A.pairTwist (p (j₁.succAbove j₂))))
            (f.1 (fun i ↦ A.pairTwist (p (j₁.succAbove (j₂.succAbove i))))
              (A.pairAct (p j₁) z)) := by rfl

/-- Unfolding lemma for `tO2I4`. -/
lemma tO2I4_eq (M : ThreeHomLeibnizRep A V) {n : ℕ}
    (f : M.TensorCochainN n) (p : Fin (n + 2) → L ⊗[K] L) (z : L) :
    tO2I4 M f p z =
      ∑ j₁ : Fin (n + 2),
        ((-1 : ℤ) ^ (j₁.1 + 1 + (n + 2))) •
          M.pairMR n (A.pairTwist (p (j₁.succAbove (Fin.last n))))
            (f.1 (fun i : Fin n ↦ A.pairTwist (p (j₁.succAbove i.castSucc))))
            (A.pairAct (p j₁) z) := by rfl

/-- Unfolding lemma for `tO3I1`. -/
lemma tO3I1_eq (M : ThreeHomLeibnizRep A V) {n : ℕ}
    (f : M.TensorCochainN n) (p : Fin (n + 2) → L ⊗[K] L) (z : L) :
    tO3I1 M f p z =
      ∑ j₁ : Fin (n + 2),
        ∑ j₂ : Fin (n + 1), ∑ k₂ : Fin (n + 1),
          if hjk₂ : j₂ < k₂ then
            (-((-1 : ℤ) ^ (j₁.1 + j₂.1))) •
              M.pairL ((A.pairTwist ^ (n + 1)) (p j₁))
                (f.1 (Function.update
                    (fun i ↦ A.pairTwist (p (j₁.succAbove (j₂.succAbove i))))
                    (k₂.pred (Fin.ne_zero_of_lt hjk₂))
                    (A.pairBracket (p (j₁.succAbove j₂)) (p (j₁.succAbove k₂)))) (A.twist z))
          else 0 := by rfl

/-- Unfolding lemma for `tO3I2`. -/
lemma tO3I2_eq (M : ThreeHomLeibnizRep A V) {n : ℕ}
    (f : M.TensorCochainN n) (p : Fin (n + 2) → L ⊗[K] L) (z : L) :
    tO3I2 M f p z =
      ∑ j₁ : Fin (n + 2), ∑ j₂ : Fin (n + 1),
        (-((-1 : ℤ) ^ (j₁.1 + j₂.1))) •
          M.pairL ((A.pairTwist ^ (n + 1)) (p j₁))
            (f.1 (fun i ↦ A.pairTwist (p (j₁.succAbove (j₂.succAbove i))))
              (A.pairAct (p (j₁.succAbove j₂)) z)) := by rfl

/-- Unfolding lemma for `tO3I3`. -/
lemma tO3I3_eq (M : ThreeHomLeibnizRep A V) {n : ℕ}
    (f : M.TensorCochainN n) (p : Fin (n + 2) → L ⊗[K] L) (z : L) :
    tO3I3 M f p z =
      ∑ j₁ : Fin (n + 2), ∑ j₂ : Fin (n + 1),
        ((-1 : ℤ) ^ (j₁.1 + j₂.1)) •
          M.pairL ((A.pairTwist ^ (n + 1)) (p j₁))
            (M.pairL ((A.pairTwist ^ n) (p (j₁.succAbove j₂)))
              (f.1 (j₂.removeNth (j₁.removeNth p)) z)) := by rfl

/-- Unfolding lemma for `tO3I4`. -/
lemma tO3I4_eq (M : ThreeHomLeibnizRep A V) {n : ℕ}
    (f : M.TensorCochainN n) (p : Fin (n + 2) → L ⊗[K] L) (z : L) :
    tO3I4 M f p z =
      ∑ j₁ : Fin (n + 2),
        ((-1 : ℤ) ^ (j₁.1 + 2 + (n + 2))) •
          M.pairL ((A.pairTwist ^ (n + 1)) (p j₁))
            (M.pairMR n (p (j₁.succAbove (Fin.last n)))
              (f.1 (fun i : Fin n ↦ p (j₁.succAbove i.castSucc))) z) := by rfl

/-- Unfolding lemma for `tO4I1`. -/
lemma tO4I1_eq (M : ThreeHomLeibnizRep A V) {n : ℕ}
    (f : M.TensorCochainN n) (p : Fin (n + 2) → L ⊗[K] L) (z : L) :
    tO4I1 M f p z =
      ∑ j₂ : Fin (n + 1), ∑ k₂ : Fin (n + 1),
        if hjk₂ : j₂ < k₂ then
          ((-1 : ℤ) ^ (n + 3 + (j₂.1 + 1))) •
            M.pairMR (n + 1) (p (Fin.last (n + 1)))
              ((f.1 (Function.update
                  (fun i ↦ A.pairTwist (p (j₂.succAbove i).castSucc))
                  (k₂.pred (Fin.ne_zero_of_lt hjk₂))
                  (A.pairBracket (p j₂.castSucc) (p k₂.castSucc)))).comp A.twist) z
        else 0 := by rfl

/-- Unfolding lemma for `tO4I2`. -/
lemma tO4I2_eq (M : ThreeHomLeibnizRep A V) {n : ℕ}
    (f : M.TensorCochainN n) (p : Fin (n + 2) → L ⊗[K] L) (z : L) :
    tO4I2 M f p z =
      ∑ j₂ : Fin (n + 1),
        ((-1 : ℤ) ^ (n + 3 + (j₂.1 + 1))) •
          M.pairMR (n + 1) (p (Fin.last (n + 1)))
            ((f.1 (fun i ↦ A.pairTwist (p (j₂.succAbove i).castSucc))).comp
              (A.pairAct (p j₂.castSucc))) z := by rfl

/-- Unfolding lemma for `tO4I3`. -/
lemma tO4I3_eq (M : ThreeHomLeibnizRep A V) {n : ℕ}
    (f : M.TensorCochainN n) (p : Fin (n + 2) → L ⊗[K] L) (z : L) :
    tO4I3 M f p z =
      ∑ j₂ : Fin (n + 1),
        ((-1 : ℤ) ^ (n + 3 + (j₂.1 + 2))) •
          M.pairMR (n + 1) (p (Fin.last (n + 1)))
            ((M.pairL ((A.pairTwist ^ n) (p j₂.castSucc))).comp
              (f.1 (j₂.removeNth (fun i : Fin (n + 1) ↦ p i.castSucc)))) z := by rfl

/-- Unfolding lemma for `tO4I4`. -/
lemma tO4I4_eq (M : ThreeHomLeibnizRep A V) {n : ℕ}
    (f : M.TensorCochainN n) (p : Fin (n + 2) → L ⊗[K] L) (z : L) :
    tO4I4 M f p z =
      ((-1 : ℤ) ^ (n + 3 + (n + 2))) •
        M.pairMR (n + 1) (p (Fin.last (n + 1)))
          (M.pairMR n (p (Fin.last n).castSucc) (f.1 (fun i : Fin n ↦ p i.castSucc.castSucc))) z :=
  by rfl

private lemma add4_congr {M : Type*} [Add M] {a₁ a₂ b₁ b₂ c₁ c₂ d₁ d₂ : M}
    (ha : a₁ = a₂) (hb : b₁ = b₂) (hc : c₁ = c₂) (hd : d₁ = d₂) :
    a₁ + b₁ + c₁ + d₁ = a₂ + b₂ + c₂ + d₂ := by
  subst ha hb hc hd; rfl

/-- Expansion of `δ (δ f)` into 16 double sums. -/
lemma tensorCoboundaryN_sq_expand (M : ThreeHomLeibnizRep A V) {n : ℕ}
    (f : M.TensorCochainN n) (p : Fin (n + 2) → L ⊗[K] L) (z : L) :
    (M.tensorCoboundaryN (n + 1) (M.tensorCoboundaryN n f)).1 p z =
      (tO1I1 M f p z + tO1I2 M f p z + tO1I3 M f p z + tO1I4 M f p z) +
      (tO2I1 M f p z + tO2I2 M f p z + tO2I3 M f p z + tO2I4 M f p z) +
      (tO3I1 M f p z + tO3I2 M f p z + tO3I3 M f p z + tO3I4 M f p z) +
      (tO4I1 M f p z + tO4I2 M f p z + tO4I3 M f p z + tO4I4 M f p z) := by
  rw [tensorCoboundaryN_apply]
  have hO1 :
      (∑ j₁ : Fin (n + 2), ∑ k₁ : Fin (n + 2),
        if hjk₁ : j₁ < k₁ then
          ((-1 : ℤ) ^ (j₁.1 + 1)) •
            (M.tensorCoboundaryN n f).1 (q1 A j₁ k₁ hjk₁ p) (A.twist z)
        else 0) = tO1I1 M f p z + tO1I2 M f p z + tO1I3 M f p z + tO1I4 M f p z := by
    simp only [tO1I1, tO1I2, tO1I3, tO1I4, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j₁ _ ↦ Finset.sum_congr rfl fun k₁ _ ↦ ?_
    by_cases hjk₁ : j₁ < k₁
    · simp only [hjk₁, ↓reduceDIte, tensorCoboundaryN_apply, smul_add, Finset.smul_sum]
      refine add4_congr ?_ ?_ ?_ ?_
      · refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
        by_cases hxy : x < y <;> simp [hxy, zsmul_neg_pow_add]
      · refine Finset.sum_congr rfl fun x _ ↦ zsmul_neg_pow_add j₁.1 x.1 _
      · refine Finset.sum_congr rfl fun x _ ↦ by
          rw [mul_zsmul_eq, neg_one_pow_succ_add_two]
      · rw [mul_zsmul_eq, ← pow_add]
    · simp only [hjk₁, ↓reduceDIte, add_zero]
  have hO2 :
      (∑ j₁ : Fin (n + 2),
        ((-1 : ℤ) ^ (j₁.1 + 1)) •
          (M.tensorCoboundaryN n f).1 (fun i ↦ A.pairTwist (p (j₁.succAbove i)))
            (A.pairAct (p j₁) z)) =
      tO2I1 M f p z + tO2I2 M f p z + tO2I3 M f p z + tO2I4 M f p z := by
    simp only [tO2I1, tO2I2, tO2I3, tO2I4]
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j₁ _ ↦ ?_
    simp only [tensorCoboundaryN_apply, smul_add, Finset.smul_sum, mul_zsmul_eq]
    refine add4_congr ?_ ?_ ?_ ?_
    · refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
      by_cases hxy : x < y
      · rw [dite_eq_left hxy, dite_eq_left hxy, zsmul_neg_pow_add]
      · rw [dite_eq_right hxy, dite_eq_right hxy, smul_zero]
    · refine Finset.sum_congr rfl fun x _ ↦ by rw [neg_one_pow_succ_add_succ]
    · refine Finset.sum_congr rfl fun x _ ↦ by
        rw [neg_one_pow_succ_add_two]
        rfl
    · rw [← pow_add]
  have hO3 :
      (∑ j₁ : Fin (n + 2),
        ((-1 : ℤ) ^ (j₁.1 + 2)) •
          M.pairL ((A.pairTwist ^ (n + 1)) (p j₁))
            ((M.tensorCoboundaryN n f).1 (j₁.removeNth p) z)) =
      tO3I1 M f p z + tO3I2 M f p z + tO3I3 M f p z + tO3I4 M f p z := by
    simp only [tO3I1, tO3I2, tO3I3, tO3I4]
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j₁ _ ↦ ?_
    simp only [tensorCoboundaryN_apply, map_add, map_sum, map_zsmul, smul_add, Finset.smul_sum,
      mul_zsmul_eq, Fin.removeNth_apply]
    refine add4_congr ?_ ?_ ?_ ?_
    · refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
      by_cases hxy : x < y
      · rw [dite_eq_left hxy, dite_eq_left hxy, map_zsmul, mul_zsmul_eq]
        have hneg : ((-1 : ℤ) ^ (j₁.1 + 2)) * ((-1 : ℤ) ^ (x.1 + 1)) =
            -((-1 : ℤ) ^ (j₁.1 + x.1)) := by
          rw [mul_comm, neg_one_pow_succ_add_two, Nat.add_comm]
        rw [hneg]
      · rw [dite_eq_right hxy, dite_eq_right hxy, map_zero, smul_zero]
    · refine Finset.sum_congr rfl fun x _ ↦ ?_
      have hneg : ((-1 : ℤ) ^ (j₁.1 + 2)) * ((-1 : ℤ) ^ (x.1 + 1)) =
          -((-1 : ℤ) ^ (j₁.1 + x.1)) := by
        rw [mul_comm, neg_one_pow_succ_add_two, Nat.add_comm]
      rw [hneg]
    · refine Finset.sum_congr rfl fun x _ ↦ by rw [neg_one_pow_two_add_two]
    · rw [← pow_add]
  have hO4 :
      ((-1 : ℤ) ^ (n + 1 + 2)) •
        M.pairMR (n + 1) (p (Fin.last (n + 1)))
          ((M.tensorCoboundaryN n f).1 (fun i : Fin (n + 1) ↦ p i.castSucc)) z =
      tO4I1 M f p z + tO4I2 M f p z + tO4I3 M f p z + tO4I4 M f p z := by
    have hlin :
        (M.tensorCoboundaryN n f).1 (fun i : Fin (n + 1) ↦ p i.castSucc) =
          (∑ j₂ : Fin (n + 1), ∑ k₂ : Fin (n + 1),
            if hjk₂ : j₂ < k₂ then
              ((-1 : ℤ) ^ (j₂.1 + 1)) •
                ((f.1 (Function.update (fun i ↦ A.pairTwist (p (j₂.succAbove i).castSucc))
                    (k₂.pred (Fin.ne_zero_of_lt hjk₂))
                    (A.pairBracket (p j₂.castSucc) (p k₂.castSucc)))).comp A.twist)
            else 0) +
          (∑ j₂ : Fin (n + 1),
            ((-1 : ℤ) ^ (j₂.1 + 1)) •
              ((f.1 (fun i ↦ A.pairTwist (p (j₂.succAbove i).castSucc))).comp
                (A.pairAct (p j₂.castSucc)))) +
          (∑ j₂ : Fin (n + 1),
            ((-1 : ℤ) ^ (j₂.1 + 2)) •
              ((M.pairL ((A.pairTwist ^ n) (p j₂.castSucc))).comp
                (f.1 (j₂.removeNth (fun i : Fin (n + 1) ↦ p i.castSucc))))) +
          ((-1 : ℤ) ^ (n + 2)) •
            M.pairMR n (p (Fin.last n).castSucc)
              (f.1 (fun i : Fin n ↦ p i.castSucc.castSucc)) := by
      ext w
      simp only [LinearMap.add_apply, LinearMap.sum_apply, LinearMap.smul_apply,
        LinearMap.comp_apply, tensorCoboundaryN_apply]
      refine congrArg (· + _) (congrArg (· + _) (congrArg (· + _) ?_))
      refine Finset.sum_congr rfl fun j₂ _ ↦ Finset.sum_congr rfl fun k₂ _ ↦ ?_
      by_cases hjk₂ : j₂ < k₂
      · rw [dite_eq_left hjk₂, dite_eq_left hjk₂]; rfl
      · rw [dite_eq_right hjk₂, dite_eq_right hjk₂, LinearMap.zero_apply]
    have hexp : n + 1 + 2 = n + 3 := by omega
    rw [hlin, hexp]
    simp only [map_add, map_sum, map_zsmul, LinearMap.add_apply, LinearMap.sum_apply,
      LinearMap.smul_apply, smul_add, Finset.smul_sum, mul_zsmul_eq, ← pow_add,
      tO4I1, tO4I2, tO4I3, tO4I4]
    refine congrArg (· + _) (congrArg (· + _) (congrArg (· + _) ?_))
    refine Finset.sum_congr rfl fun j₂ _ ↦ Finset.sum_congr rfl fun k₂ _ ↦ ?_
    by_cases hjk₂ : j₂ < k₂
    · rw [dite_eq_left hjk₂, dite_eq_left hjk₂, map_zsmul, LinearMap.smul_apply,
        mul_zsmul_eq, ← pow_add]
    · rw [dite_eq_right hjk₂, dite_eq_right hjk₂, map_zero, LinearMap.zero_apply, smul_zero]
  have hO1' :
      (∑ j₁ : Fin (n + 2), ∑ k₁ : Fin (n + 2),
        if hjk₁ : j₁ < k₁ then
          ((-1 : ℤ) ^ (j₁.1 + 1)) •
            (M.tensorCoboundaryN n f).1
              (Function.update (fun i ↦ A.pairTwist (p (j₁.succAbove i)))
                (k₁.pred (Fin.ne_zero_of_lt hjk₁)) (A.pairBracket (p j₁) (p k₁)))
              (A.twist z)
        else 0) = tO1I1 M f p z + tO1I2 M f p z + tO1I3 M f p z + tO1I4 M f p z := hO1
  rw [hO1', hO2, hO3, hO4]

/-! #### Group A: `(O1, I1) = 0` -/

private noncomputable def o1I1OffTerm (A : ThreeHomLeibnizAlgebra K L) {n : ℕ}
    (f : MultilinearMap (RingHom.id K) (fun _ : Fin n ↦ L ⊗[K] L) (L →ₗ[K] V))
    (p : Fin (n + 2) → L ⊗[K] L) (z : L)
    (a₁ : Fin (n + 2)) (j₂ : Fin (n + 1)) (b₁ b₂ : Fin (n + 2)) : V :=
  let a₂ : Fin (n + 2) := a₁.succAbove j₂
  if a₁ < b₁ ∧ a₂ < b₂ ∧ b₁ ≠ a₂ ∧ b₁ ≠ b₂ ∧ b₂ ≠ a₁ then
    ((-1 : ℤ) ^ (a₁.1 + j₂.1)) •
      f (j₂.removeNth (a₁.removeNth
          (Function.update
            (Function.update (fun t ↦ A.pairTwist (A.pairTwist (p t)))
              b₁ (A.pairTwist (A.pairBracket (p a₁) (p b₁))))
            b₂ (A.pairTwist (A.pairBracket (p a₂) (p b₂))))))
        (A.twist (A.twist z))
  else 0

private lemma sum_o1I1OffTerm_eq_zero (A : ThreeHomLeibnizAlgebra K L) {n : ℕ}
    (f : MultilinearMap (RingHom.id K) (fun _ : Fin n ↦ L ⊗[K] L) (L →ₗ[K] V))
    (p : Fin (n + 2) → L ⊗[K] L) (z : L) :
    (∑ a₁ : Fin (n + 2), ∑ j₂ : Fin (n + 1), ∑ b₁ : Fin (n + 2), ∑ b₂ : Fin (n + 2),
      o1I1OffTerm A f p z a₁ j₂ b₁ b₂) = 0 := by
  refine sum_fin_pair_eq_zero_of_skew
    (fun a₁ j₂ ↦ ∑ b₁ : Fin (n + 2), ∑ b₂ : Fin (n + 2), o1I1OffTerm A f p z a₁ j₂ b₁ b₂) ?_
  intro a₁ j₂
  rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun b₁ _ ↦ ?_
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun b₂ _ ↦ ?_
  dsimp only [o1I1OffTerm]
  have hback : (a₁.succAbove j₂).succAbove (j₂.predAbove a₁) = a₁ :=
    predAbove_of_succAbove_eq a₁ j₂
  rw [hback]
  by_cases h1 : a₁.succAbove j₂ < b₂ ∧ a₁ < b₁ ∧ b₂ ≠ a₁ ∧ b₂ ≠ b₁ ∧ b₁ ≠ a₁.succAbove j₂
  · have h2 : a₁ < b₁ ∧ a₁.succAbove j₂ < b₂ ∧ b₁ ≠ a₁.succAbove j₂ ∧
        b₁ ≠ b₂ ∧ b₂ ≠ a₁ :=
      ⟨h1.2.1, h1.1, h1.2.2.2.2, h1.2.2.2.1.symm, h1.2.2.1⟩
    rw [ite_eq_left h1, ite_eq_left h2, neg_one_pow_succAbove_predAbove a₁ j₂, neg_smul]
    congr 1; congr 1
    refine congrArg (fun q ↦ f q (A.twist (A.twist z))) ?_
    rw [Function.update_comm h2.2.2.2.1.symm]
    exact (removeNth_removeNth_swap a₁ j₂ _).symm
  · have h2 : ¬ (a₁ < b₁ ∧ a₁.succAbove j₂ < b₂ ∧ b₁ ≠ a₁.succAbove j₂ ∧
        b₁ ≠ b₂ ∧ b₂ ≠ a₁) := by
      intro hh
      exact h1 ⟨hh.2.1, hh.1, hh.2.2.2.2, hh.2.2.2.1.symm, hh.2.2.1⟩
    rw [ite_eq_right h1, ite_eq_right h2, neg_zero]

private noncomputable def o1I1SingleTerm (A : ThreeHomLeibnizAlgebra K L) {n : ℕ}
    (f : MultilinearMap (RingHom.id K) (fun _ : Fin n ↦ L ⊗[K] L) (L →ₗ[K] V))
    (p : Fin (n + 2) → L ⊗[K] L) (z : L)
    (j₁ k₁ : Fin (n + 2)) (hjk₁ : j₁ < k₁) (j₂ k₂ : Fin (n + 1)) (hjk₂ : j₂ < k₂) : V :=
  ((-1 : ℤ) ^ (j₁.1 + j₂.1)) •
    f (Function.update
        (fun i ↦ A.pairTwist (q1 A j₁ k₁ hjk₁ p (j₂.succAbove i)))
        (k₂.pred (Fin.ne_zero_of_lt hjk₂))
        (A.pairBracket (q1 A j₁ k₁ hjk₁ p j₂) (q1 A j₁ k₁ hjk₁ p k₂)))
      (A.twist (A.twist z))

private noncomputable def o1I1OffInner (A : ThreeHomLeibnizAlgebra K L) {n : ℕ}
    (f : MultilinearMap (RingHom.id K) (fun _ : Fin n ↦ L ⊗[K] L) (L →ₗ[K] V))
    (p : Fin (n + 2) → L ⊗[K] L) (z : L)
    (j₁ k₁ : Fin (n + 2)) (hjk₁ : j₁ < k₁) (j₂ k₂ : Fin (n + 1)) : V :=
  if h : j₂ < k₂ ∧ j₂ ≠ k₁.pred (Fin.ne_zero_of_lt hjk₁) ∧
      k₂ ≠ k₁.pred (Fin.ne_zero_of_lt hjk₁) then
    o1I1SingleTerm A f p z j₁ k₁ hjk₁ j₂ k₂ h.1
  else 0

private noncomputable def o1I1OffSum (A : ThreeHomLeibnizAlgebra K L) {n : ℕ}
    (f : MultilinearMap (RingHom.id K) (fun _ : Fin n ↦ L ⊗[K] L) (L →ₗ[K] V))
    (p : Fin (n + 2) → L ⊗[K] L) (z : L) : V :=
  ∑ j₁ : Fin (n + 2), ∑ k₁ : Fin (n + 2),
    if hjk₁ : j₁ < k₁ then
      ∑ j₂ : Fin (n + 1), ∑ k₂ : Fin (n + 1), o1I1OffInner A f p z j₁ k₁ hjk₁ j₂ k₂
    else 0

private noncomputable def o1I1DiagSum (A : ThreeHomLeibnizAlgebra K L) {n : ℕ}
    (f : MultilinearMap (RingHom.id K) (fun _ : Fin n ↦ L ⊗[K] L) (L →ₗ[K] V))
    (p : Fin (n + 2) → L ⊗[K] L) (z : L) : V :=
  ∑ j₁ : Fin (n + 2), ∑ k₁ : Fin (n + 2),
    if hjk₁ : j₁ < k₁ then
      ∑ j₂ : Fin (n + 1), ∑ k₂ : Fin (n + 1),
        if h : j₂ < k₂ ∧ (j₂ = k₁.pred (Fin.ne_zero_of_lt hjk₁) ∨
            k₂ = k₁.pred (Fin.ne_zero_of_lt hjk₁)) then
          o1I1SingleTerm A f p z j₁ k₁ hjk₁ j₂ k₂ h.1
        else 0
    else 0

private lemma tO1I1_off_eq (M : ThreeHomLeibnizRep A V) {n : ℕ}
    (f : M.TensorCochainN n) (p : Fin (n + 2) → L ⊗[K] L) (z : L) :
    o1I1OffSum A f.1 p z =
      (∑ a₁ : Fin (n + 2), ∑ j₂ : Fin (n + 1), ∑ b₁ : Fin (n + 2), ∑ b₂ : Fin (n + 2),
        o1I1OffTerm A f.1 p z a₁ j₂ b₁ b₂) := by
  dsimp only [o1I1OffSum]
  refine Finset.sum_congr rfl fun j₁ _ ↦ ?_
  have hpush : (∑ k₁ : Fin (n + 2),
      if hjk₁ : j₁ < k₁ then
        ∑ j₂ : Fin (n + 1), ∑ k₂ : Fin (n + 1), o1I1OffInner A f.1 p z j₁ k₁ hjk₁ j₂ k₂
      else 0) =
      ∑ j₂ : Fin (n + 1), ∑ k₁ : Fin (n + 2),
        if hjk₁ : j₁ < k₁ then
          ∑ k₂ : Fin (n + 1), o1I1OffInner A f.1 p z j₁ k₁ hjk₁ j₂ k₂
        else 0 := by
    have hsplit_if : ∀ k₁ : Fin (n + 2),
        (if hjk₁ : j₁ < k₁ then
          ∑ j₂ : Fin (n + 1), ∑ k₂ : Fin (n + 1), o1I1OffInner A f.1 p z j₁ k₁ hjk₁ j₂ k₂
        else 0) =
        ∑ j₂ : Fin (n + 1),
          if hjk₁ : j₁ < k₁ then
            ∑ k₂ : Fin (n + 1), o1I1OffInner A f.1 p z j₁ k₁ hjk₁ j₂ k₂
          else 0 := fun k₁ ↦ by by_cases hjk₁ : j₁ < k₁ <;> simp [hjk₁]
    simp_rw [hsplit_if]
    exact Finset.sum_comm
  rw [hpush]
  dsimp only [o1I1OffInner, o1I1SingleTerm]
  refine Finset.sum_congr rfl fun j₂ _ ↦ Finset.sum_congr rfl fun k₁ _ ↦ ?_
  by_cases hjk₁ : j₁ < k₁
  · rw [dite_eq_left hjk₁]
    rw [← sum_fin_succAbove_eq j₁ (fun b₂ ↦ o1I1OffTerm A f.1 p z j₁ j₂ k₁ b₂) (by
      dsimp only [o1I1OffTerm]
      have hne : ¬ (j₁ < k₁ ∧ j₁.succAbove j₂ < j₁ ∧ k₁ ≠ j₁.succAbove j₂ ∧
          k₁ ≠ j₁ ∧ j₁ ≠ j₁) := fun h ↦ h.2.2.2.2 rfl
      rw [ite_eq_right hne])]
    refine Finset.sum_congr rfl fun k₂ _ ↦ ?_
    dsimp only [o1I1OffTerm]
    have hk₁' : j₁.succAbove (k₁.pred (Fin.ne_zero_of_lt hjk₁)) = k₁ :=
      succAbove_pred_of_lt hjk₁
    have hcond :
        (j₂ < k₂ ∧ j₂ ≠ k₁.pred (Fin.ne_zero_of_lt hjk₁) ∧
          k₂ ≠ k₁.pred (Fin.ne_zero_of_lt hjk₁)) ↔
        (j₁ < k₁ ∧ j₁.succAbove j₂ < j₁.succAbove k₂ ∧ k₁ ≠ j₁.succAbove j₂ ∧
          k₁ ≠ j₁.succAbove k₂ ∧ j₁.succAbove k₂ ≠ j₁) := by
      constructor
      · rintro ⟨h1, h2, h3⟩
        refine ⟨hjk₁, Fin.succAbove_lt_succAbove_iff.mpr h1, ?_, ?_, Fin.succAbove_ne j₁ k₂⟩
        · intro h; apply h2; exact Fin.succAbove_right_injective (h.symm.trans hk₁'.symm)
        · intro h; apply h3; exact Fin.succAbove_right_injective (h.symm.trans hk₁'.symm)
      · rintro ⟨_, h2, h3, h4, _⟩
        refine ⟨Fin.succAbove_lt_succAbove_iff.mp h2, ?_, ?_⟩
        · intro h; apply h3; rw [h, hk₁']
        · intro h; apply h4; rw [h, hk₁']
    by_cases h : j₂ < k₂ ∧ j₂ ≠ k₁.pred (Fin.ne_zero_of_lt hjk₁) ∧
        k₂ ≠ k₁.pred (Fin.ne_zero_of_lt hjk₁)
    · have h' := hcond.mp h
      rw [dite_eq_left h, ite_eq_left h']
      congr 1
      refine congrArg (fun q ↦ f.1 q (A.twist (A.twist z))) ?_
      ext i
      simp only [Fin.removeNth_apply]
      by_cases hik₂ : i = k₂.pred (Fin.ne_zero_of_lt h.1)
      · subst hik₂
        have hpos : j₂.succAbove (k₂.pred (Fin.ne_zero_of_lt h.1)) = k₂ :=
          succAbove_pred_of_lt h.1
        rw [Function.update_self, hpos, Function.update_self]
        rw [q1_apply_ne hjk₁ p h.2.1, q1_apply_ne hjk₁ p h.2.2, A.pairTwist_pairBracket]
      · rw [Function.update_of_ne hik₂]
        have hj₂k₂ : j₁.succAbove (j₂.succAbove i) ≠ j₁.succAbove k₂ := by
          intro heq
          apply hik₂
          have heq' := Fin.succAbove_right_injective heq
          have : j₂.succAbove (k₂.pred (Fin.ne_zero_of_lt h.1)) = k₂ :=
            succAbove_pred_of_lt h.1
          exact Fin.succAbove_right_injective (heq'.trans this.symm)
        rw [Function.update_of_ne hj₂k₂]
        by_cases hij : j₂.succAbove i = k₁.pred (Fin.ne_zero_of_lt hjk₁)
        · rw [hij, q1_apply_self, hk₁', Function.update_self]
        · rw [q1_apply_ne hjk₁ p hij]
          have hnek₁ : j₁.succAbove (j₂.succAbove i) ≠ k₁ := by
            intro heq; apply hij
            exact Fin.succAbove_right_injective (heq.trans hk₁'.symm)
          rw [Function.update_of_ne hnek₁]
    · have h' : ¬ (j₁ < k₁ ∧ j₁.succAbove j₂ < j₁.succAbove k₂ ∧ k₁ ≠ j₁.succAbove j₂ ∧
          k₁ ≠ j₁.succAbove k₂ ∧ j₁.succAbove k₂ ≠ j₁) := fun hh ↦ h (hcond.mpr hh)
      rw [dite_eq_right h, ite_eq_right h']
  · rw [dite_eq_right hjk₁]
    symm
    refine Finset.sum_eq_zero fun b₂ _ ↦ ?_
    dsimp only [o1I1OffTerm]
    simp [hjk₁]

private noncomputable def o1I1LeftTerm (A : ThreeHomLeibnizAlgebra K L) {n : ℕ}
    (f : MultilinearMap (RingHom.id K) (fun _ : Fin n ↦ L ⊗[K] L) (L →ₗ[K] V))
    (p : Fin (n + 2) → L ⊗[K] L) (z : L)
    (j₁ k₁ : Fin (n + 2)) (hjk₁ : j₁ < k₁) (k₂ : Fin (n + 1))
    (hk₂ : k₁.pred (Fin.ne_zero_of_lt hjk₁) < k₂) : V :=
  ((-1 : ℤ) ^ (j₁.1 + (k₁.pred (Fin.ne_zero_of_lt hjk₁)).1)) •
    f (Function.update
        (fun i ↦ A.pairTwist (q1 A j₁ k₁ hjk₁ p
          ((k₁.pred (Fin.ne_zero_of_lt hjk₁)).succAbove i)))
        (k₂.pred (Fin.ne_zero_of_lt hk₂))
        (A.pairBracket (q1 A j₁ k₁ hjk₁ p (k₁.pred (Fin.ne_zero_of_lt hjk₁)))
          (q1 A j₁ k₁ hjk₁ p k₂)))
      (A.twist (A.twist z))

private noncomputable def o1I1RightTerm (A : ThreeHomLeibnizAlgebra K L) {n : ℕ}
    (f : MultilinearMap (RingHom.id K) (fun _ : Fin n ↦ L ⊗[K] L) (L →ₗ[K] V))
    (p : Fin (n + 2) → L ⊗[K] L) (z : L)
    (j₁ k₁ : Fin (n + 2)) (hjk₁ : j₁ < k₁) (j₂ : Fin (n + 1))
    (hj₂ : j₂ < k₁.pred (Fin.ne_zero_of_lt hjk₁)) : V :=
  ((-1 : ℤ) ^ (j₁.1 + j₂.1)) •
    f (Function.update
        (fun i ↦ A.pairTwist (q1 A j₁ k₁ hjk₁ p (j₂.succAbove i)))
        ((k₁.pred (Fin.ne_zero_of_lt hjk₁)).pred (Fin.ne_zero_of_lt hj₂))
        (A.pairBracket (q1 A j₁ k₁ hjk₁ p j₂)
          (q1 A j₁ k₁ hjk₁ p (k₁.pred (Fin.ne_zero_of_lt hjk₁)))))
      (A.twist (A.twist z))

private noncomputable def o1I1LeftSum (A : ThreeHomLeibnizAlgebra K L) {n : ℕ}
    (f : MultilinearMap (RingHom.id K) (fun _ : Fin n ↦ L ⊗[K] L) (L →ₗ[K] V))
    (p : Fin (n + 2) → L ⊗[K] L) (z : L) : V :=
  ∑ j₁ : Fin (n + 2), ∑ k₁ : Fin (n + 2),
    if hjk₁ : j₁ < k₁ then
      ∑ k₂ : Fin (n + 1),
        if hk₂ : k₁.pred (Fin.ne_zero_of_lt hjk₁) < k₂ then
          o1I1LeftTerm A f p z j₁ k₁ hjk₁ k₂ hk₂
        else 0
    else 0

private noncomputable def o1I1RightLeSum (A : ThreeHomLeibnizAlgebra K L) {n : ℕ}
    (f : MultilinearMap (RingHom.id K) (fun _ : Fin n ↦ L ⊗[K] L) (L →ₗ[K] V))
    (p : Fin (n + 2) → L ⊗[K] L) (z : L) : V :=
  ∑ j₁ : Fin (n + 2), ∑ k₁ : Fin (n + 2),
    if hjk₁ : j₁ < k₁ then
      ∑ j₂ : Fin (n + 1),
        if hj₂ : j₂ < k₁.pred (Fin.ne_zero_of_lt hjk₁) ∧ j₁.1 ≤ j₂.1 then
          o1I1RightTerm A f p z j₁ k₁ hjk₁ j₂ hj₂.1
        else 0
    else 0

private noncomputable def o1I1RightLtSum (A : ThreeHomLeibnizAlgebra K L) {n : ℕ}
    (f : MultilinearMap (RingHom.id K) (fun _ : Fin n ↦ L ⊗[K] L) (L →ₗ[K] V))
    (p : Fin (n + 2) → L ⊗[K] L) (z : L) : V :=
  ∑ j₁ : Fin (n + 2), ∑ k₁ : Fin (n + 2),
    if hjk₁ : j₁ < k₁ then
      ∑ j₂ : Fin (n + 1),
        if hj₂ : j₂ < k₁.pred (Fin.ne_zero_of_lt hjk₁) ∧ j₂.1 < j₁.1 then
          o1I1RightTerm A f p z j₁ k₁ hjk₁ j₂ hj₂.1
        else 0
    else 0

private lemma tO1I1_diag_eq_zero (M : ThreeHomLeibnizRep A V) {n : ℕ}
    (f : M.TensorCochainN n) (p : Fin (n + 2) → L ⊗[K] L) (z : L) :
    o1I1DiagSum A f.1 p z = 0 := by
  have hpos_ne : ∀ (a b c : Fin (n + 2)) (hab : a < b) (hbc : b < c),
      c.pred (Fin.ne_zero_of_lt (lt_trans hab hbc)) ≠ 0 := by
    intro a b c hab hbc
    exact Fin.ne_zero_of_lt (Fin.lt_def.mpr (by
      have : b.1 < c.1 := hbc
      have : 0 < b.1 := Nat.lt_of_le_of_lt (Nat.zero_le _) hab
      have hzero : ((0 : Fin (n + 1)) : ℕ) = 0 := rfl
      rw [hzero, Fin.val_pred]
      omega))
  let S (a b c : Fin (n + 2)) (hab : a < b) (hbc : b < c) (val : L ⊗[K] L) : V :=
    let pos : Fin n :=
      (c.pred (Fin.ne_zero_of_lt (lt_trans hab hbc))).pred (hpos_ne a b c hab hbc)
    f.1 (Function.update
        (fun i : Fin n ↦ A.pairTwist (A.pairTwist
          (p (a.succAbove ((b.pred (Fin.ne_zero_of_lt hab)).succAbove i)))))
        pos val)
      (A.twist (A.twist z))
  have hpos_eq : ∀ (a b c : Fin (n + 2)) (hab : a < b) (hbc : b < c) (pos' : Fin n)
      (hpos' : a.succAbove ((b.pred (Fin.ne_zero_of_lt hab)).succAbove pos') = c),
      ∀ val : L ⊗[K] L,
        f.1 (Function.update
            (fun i : Fin n ↦ A.pairTwist (A.pairTwist
              (p (a.succAbove ((b.pred (Fin.ne_zero_of_lt hab)).succAbove i)))))
            pos' val)
          (A.twist (A.twist z)) = S a b c hab hbc val := by
    intro a b c hab hbc pos' hpos' val
    dsimp only [S]
    have hc_pos : a.succAbove ((b.pred (Fin.ne_zero_of_lt hab)).succAbove
        ((c.pred (Fin.ne_zero_of_lt (lt_trans hab hbc))).pred (hpos_ne a b c hab hbc))) = c := by
      have h1 : (b.pred (Fin.ne_zero_of_lt hab)).succAbove
          ((c.pred (Fin.ne_zero_of_lt (lt_trans hab hbc))).pred (hpos_ne a b c hab hbc)) =
          c.pred (Fin.ne_zero_of_lt (lt_trans hab hbc)) := by
        apply succAbove_pred_of_lt
        rw [Fin.lt_def, Fin.val_pred, Fin.val_pred]
        have : b.1 < c.1 := hbc
        omega
      rw [h1, succAbove_pred_of_lt (lt_trans hab hbc)]
    have heq : pos' = (c.pred (Fin.ne_zero_of_lt (lt_trans hab hbc))).pred
        (hpos_ne a b c hab hbc) :=
      Fin.succAbove_right_injective (Fin.succAbove_right_injective (hpos'.trans hc_pos.symm))
    rw [heq]
  have hsplit :
      o1I1DiagSum A f.1 p z =
      (∑ a : Fin (n + 2), ∑ b : Fin (n + 2), ∑ c : Fin (n + 2),
        if hab : a < b then if hbc : b < c then
          (-((-1 : ℤ) ^ (a.1 + b.1))) • S a b c hab hbc
            (A.pairBracket (A.pairBracket (p a) (p b)) (A.pairTwist (p c)))
        else 0 else 0) +
      (∑ a : Fin (n + 2), ∑ b : Fin (n + 2), ∑ c : Fin (n + 2),
        if hab : a < b then if hbc : b < c then
          (-((-1 : ℤ) ^ (a.1 + b.1))) • S a b c hab hbc
            (A.pairBracket (A.pairTwist (p b)) (A.pairBracket (p a) (p c)))
        else 0 else 0) +
      (∑ a : Fin (n + 2), ∑ b : Fin (n + 2), ∑ c : Fin (n + 2),
        if hab : a < b then if hbc : b < c then
          ((-1 : ℤ) ^ (a.1 + b.1)) • S a b c hab hbc
            (A.pairBracket (A.pairTwist (p a)) (A.pairBracket (p b) (p c)))
        else 0 else 0) := by
    have hcases :
        o1I1DiagSum A f.1 p z =
          o1I1LeftSum A f.1 p z + o1I1RightLeSum A f.1 p z + o1I1RightLtSum A f.1 p z := by
      dsimp only [o1I1DiagSum, o1I1LeftSum, o1I1RightLeSum, o1I1RightLtSum]
      simp only [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j₁ _ ↦ Finset.sum_congr rfl fun k₁ _ ↦ ?_
      by_cases hjk₁ : j₁ < k₁
      · simp only [hjk₁, ↓reduceDIte]
        have hswap :
            (∑ j₂ : Fin (n + 1), ∑ k₂ : Fin (n + 1),
              if h : j₂ < k₂ ∧ (j₂ = k₁.pred (Fin.ne_zero_of_lt hjk₁) ∨
                  k₂ = k₁.pred (Fin.ne_zero_of_lt hjk₁)) then
                o1I1SingleTerm A f.1 p z j₁ k₁ hjk₁ j₂ k₂ h.1
              else 0) =
            (∑ j₂ : Fin (n + 1), ∑ k₂ : Fin (n + 1),
              if h : j₂ < k₂ ∧ j₂ = k₁.pred (Fin.ne_zero_of_lt hjk₁) then
                o1I1SingleTerm A f.1 p z j₁ k₁ hjk₁ j₂ k₂ h.1
              else 0) +
            (∑ j₂ : Fin (n + 1), ∑ k₂ : Fin (n + 1),
              if h : j₂ < k₂ ∧ k₂ = k₁.pred (Fin.ne_zero_of_lt hjk₁) then
                o1I1SingleTerm A f.1 p z j₁ k₁ hjk₁ j₂ k₂ h.1
              else 0) := by
          simp only [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun j₂ _ ↦ Finset.sum_congr rfl fun k₂ _ ↦ ?_
          by_cases h1 : j₂ < k₂
          · by_cases h2 : j₂ = k₁.pred (Fin.ne_zero_of_lt hjk₁)
            · have hne : k₂ ≠ k₁.pred (Fin.ne_zero_of_lt hjk₁) := by
                intro hh; subst h2; exact absurd (h1.trans_eq hh) (lt_irrefl _)
              simp [h2, hne]
            · by_cases h3 : k₂ = k₁.pred (Fin.ne_zero_of_lt hjk₁) <;> simp [h1, h2, h3]
          · simp [h1]
        rw [hswap]
        dsimp only [o1I1SingleTerm, o1I1LeftTerm, o1I1RightTerm]
        have hleft :
            (∑ j₂ : Fin (n + 1), ∑ k₂ : Fin (n + 1),
              if h : j₂ < k₂ ∧ j₂ = k₁.pred (Fin.ne_zero_of_lt hjk₁) then
                ((-1 : ℤ) ^ (j₁.1 + j₂.1)) •
                  f.1 (Function.update
                      (fun i ↦ A.pairTwist (q1 A j₁ k₁ hjk₁ p (j₂.succAbove i)))
                      (k₂.pred (Fin.ne_zero_of_lt h.1))
                      (A.pairBracket (q1 A j₁ k₁ hjk₁ p j₂) (q1 A j₁ k₁ hjk₁ p k₂)))
                    (A.twist (A.twist z))
              else 0) =
            ∑ k₂ : Fin (n + 1),
              if hk₂ : k₁.pred (Fin.ne_zero_of_lt hjk₁) < k₂ then
                ((-1 : ℤ) ^ (j₁.1 + (k₁.pred (Fin.ne_zero_of_lt hjk₁)).1)) •
                  f.1 (Function.update
                      (fun i ↦ A.pairTwist (q1 A j₁ k₁ hjk₁ p
                        ((k₁.pred (Fin.ne_zero_of_lt hjk₁)).succAbove i)))
                      (k₂.pred (Fin.ne_zero_of_lt hk₂))
                      (A.pairBracket (q1 A j₁ k₁ hjk₁ p (k₁.pred (Fin.ne_zero_of_lt hjk₁)))
                        (q1 A j₁ k₁ hjk₁ p k₂)))
                    (A.twist (A.twist z))
              else 0 := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun k₂ _ ↦ ?_
          rw [Finset.sum_eq_single (k₁.pred (Fin.ne_zero_of_lt hjk₁))]
          · by_cases hk₂ : k₁.pred (Fin.ne_zero_of_lt hjk₁) < k₂ <;> simp [hk₂]
          · intro j₂ _ hj₂; simp [hj₂]
          · intro hmem; exact absurd (Finset.mem_univ _) hmem
        have hright :
            (∑ j₂ : Fin (n + 1), ∑ k₂ : Fin (n + 1),
              if h : j₂ < k₂ ∧ k₂ = k₁.pred (Fin.ne_zero_of_lt hjk₁) then
                ((-1 : ℤ) ^ (j₁.1 + j₂.1)) •
                  f.1 (Function.update
                      (fun i ↦ A.pairTwist (q1 A j₁ k₁ hjk₁ p (j₂.succAbove i)))
                      (k₂.pred (Fin.ne_zero_of_lt h.1))
                      (A.pairBracket (q1 A j₁ k₁ hjk₁ p j₂) (q1 A j₁ k₁ hjk₁ p k₂)))
                    (A.twist (A.twist z))
              else 0) =
            (∑ j₂ : Fin (n + 1),
              if hj₂ : j₂ < k₁.pred (Fin.ne_zero_of_lt hjk₁) ∧ j₁.1 ≤ j₂.1 then
                ((-1 : ℤ) ^ (j₁.1 + j₂.1)) •
                  f.1 (Function.update
                      (fun i ↦ A.pairTwist (q1 A j₁ k₁ hjk₁ p (j₂.succAbove i)))
                      ((k₁.pred (Fin.ne_zero_of_lt hjk₁)).pred (Fin.ne_zero_of_lt hj₂.1))
                      (A.pairBracket (q1 A j₁ k₁ hjk₁ p j₂)
                        (q1 A j₁ k₁ hjk₁ p (k₁.pred (Fin.ne_zero_of_lt hjk₁)))))
                    (A.twist (A.twist z))
              else 0) +
            (∑ j₂ : Fin (n + 1),
              if hj₂ : j₂ < k₁.pred (Fin.ne_zero_of_lt hjk₁) ∧ j₂.1 < j₁.1 then
                ((-1 : ℤ) ^ (j₁.1 + j₂.1)) •
                  f.1 (Function.update
                      (fun i ↦ A.pairTwist (q1 A j₁ k₁ hjk₁ p (j₂.succAbove i)))
                      ((k₁.pred (Fin.ne_zero_of_lt hjk₁)).pred (Fin.ne_zero_of_lt hj₂.1))
                      (A.pairBracket (q1 A j₁ k₁ hjk₁ p j₂)
                        (q1 A j₁ k₁ hjk₁ p (k₁.pred (Fin.ne_zero_of_lt hjk₁)))))
                    (A.twist (A.twist z))
              else 0) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun j₂ _ ↦ ?_
          rw [Finset.sum_eq_single (k₁.pred (Fin.ne_zero_of_lt hjk₁))]
          · by_cases hlt : j₂ < k₁.pred (Fin.ne_zero_of_lt hjk₁) <;>
              by_cases hle : j₁.1 ≤ j₂.1
            · simp [hlt, hle, Nat.not_lt.mpr hle]
            · simp [hlt, hle, Nat.lt_of_not_le hle]
            · simp [hlt, hle]
            · simp [hlt, hle]
          · intro k₂ _ hk₂; simp [hk₂]
          · intro hmem; exact absurd (Finset.mem_univ _) hmem
        rw [hleft, hright, add_assoc]
      · simp [hjk₁]
    rw [hcases]
    have hP1 :
        o1I1LeftSum A f.1 p z =
        ∑ a : Fin (n + 2), ∑ b : Fin (n + 2), ∑ c : Fin (n + 2),
          if hab : a < b then if hbc : b < c then
            (-((-1 : ℤ) ^ (a.1 + b.1))) • S a b c hab hbc
              (A.pairBracket (A.pairBracket (p a) (p b)) (A.pairTwist (p c)))
          else 0 else 0 := by
      dsimp only [o1I1LeftSum, o1I1LeftTerm]
      refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
      by_cases hab : a < b
      · simp only [hab, ↓reduceDIte]
        rw [← sum_fin_succAbove_eq a (fun c ↦
          if hbc : b < c then
            (-((-1 : ℤ) ^ (a.1 + b.1))) • S a b c hab hbc
              (A.pairBracket (A.pairBracket (p a) (p b)) (A.pairTwist (p c)))
          else 0) (by simp [Fin.lt_asymm hab])]
        refine Finset.sum_congr rfl fun k₂ _ ↦ ?_
        have hk₂_iff : b.pred (Fin.ne_zero_of_lt hab) < k₂ ↔ b < a.succAbove k₂ := by
          conv_rhs => rw [← succAbove_pred_of_lt hab]
          exact Fin.succAbove_lt_succAbove_iff.symm
        by_cases hk₂ : b.pred (Fin.ne_zero_of_lt hab) < k₂
        · have hbc : b < a.succAbove k₂ := hk₂_iff.mp hk₂
          simp only [hk₂, hbc, ↓reduceDIte]
          rw [neg_one_pow_pred_of_lt hab]
          congr 1
          have hfun :
              (fun i ↦ A.pairTwist (q1 A a b hab p
                ((b.pred (Fin.ne_zero_of_lt hab)).succAbove i))) =
              (fun i ↦ A.pairTwist (A.pairTwist (p
                (a.succAbove ((b.pred (Fin.ne_zero_of_lt hab)).succAbove i))))) := by
            ext i
            rw [q1_apply_ne hab p (Fin.succAbove_ne _ i)]
          have hbr :
              A.pairBracket (q1 A a b hab p (b.pred (Fin.ne_zero_of_lt hab)))
                (q1 A a b hab p k₂) =
              A.pairBracket (A.pairBracket (p a) (p b)) (A.pairTwist (p (a.succAbove k₂))) := by
            rw [q1_apply_self, q1_apply_ne hab p (ne_of_gt hk₂)]
          rw [hfun, hbr]
          apply hpos_eq a b (a.succAbove k₂) hab hbc
          rw [succAbove_pred_of_lt hk₂]
        · have hbc : ¬ b < a.succAbove k₂ := fun hh ↦ hk₂ (hk₂_iff.mpr hh)
          simp [hk₂, hbc]
      · simp [hab]
    have hP2 :
        o1I1RightLeSum A f.1 p z =
        ∑ a : Fin (n + 2), ∑ b : Fin (n + 2), ∑ c : Fin (n + 2),
          if hab : a < b then if hbc : b < c then
            (-((-1 : ℤ) ^ (a.1 + b.1))) • S a b c hab hbc
              (A.pairBracket (A.pairTwist (p b)) (A.pairBracket (p a) (p c)))
          else 0 else 0 := by
      dsimp only [o1I1RightLeSum, o1I1RightTerm]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      calc
        _ = ∑ c : Fin (n + 2), ∑ j₂ : Fin (n + 1),
              if h : a < a.succAbove j₂ ∧ a.succAbove j₂ < c then
                (-((-1 : ℤ) ^ (a.1 + (a.succAbove j₂).1))) • S a (a.succAbove j₂) c h.1 h.2
                  (A.pairBracket (A.pairTwist (p (a.succAbove j₂))) (A.pairBracket (p a) (p c)))
              else 0 := by
          refine Finset.sum_congr rfl fun c _ ↦ ?_
          by_cases hac : a < c
          · simp only [hac, ↓reduceDIte]
            refine Finset.sum_congr rfl fun j₂ _ ↦ ?_
            have hcond : (j₂ < c.pred (Fin.ne_zero_of_lt hac) ∧ a.1 ≤ j₂.1) ↔
                (a < a.succAbove j₂ ∧ a.succAbove j₂ < c) := by
              constructor
              · rintro ⟨h1, h2⟩
                have hlt : a.succAbove j₂ < c := by
                  rw [← succAbove_pred_of_lt hac]
                  exact Fin.succAbove_lt_succAbove_iff.mpr h1
                have hgt : a < a.succAbove j₂ := by
                  rw [Fin.succAbove_of_le_castSucc _ _ (Fin.le_def.mpr h2)]
                  exact Fin.lt_def.mpr (by simp [Fin.val_succ]; omega)
                exact ⟨hgt, hlt⟩
              · rintro ⟨h1, h2⟩
                have h1' : a.1 ≤ j₂.1 := by
                  by_contra hlt
                  have hlt' : j₂.castSucc < a := Fin.lt_def.mpr (Nat.lt_of_not_le hlt)
                  rw [Fin.succAbove_of_castSucc_lt _ _ hlt'] at h1
                  have : j₂.1 < a.1 := hlt'
                  have : a.1 < j₂.1 := h1
                  omega
                have h2' : j₂ < c.pred (Fin.ne_zero_of_lt hac) := by
                  rw [← succAbove_pred_of_lt hac] at h2
                  exact Fin.succAbove_lt_succAbove_iff.mp h2
                exact ⟨h2', h1'⟩
            by_cases h1 : j₂ < c.pred (Fin.ne_zero_of_lt hac) ∧ a.1 ≤ j₂.1
            · have h2 := hcond.mp h1
              rw [dite_eq_left h1, dite_eq_left h2]
              have hle : a ≤ j₂.castSucc := Fin.le_def.mpr h1.2
              have hbval : (a.succAbove j₂).1 = j₂.1 + 1 := by
                rw [Fin.succAbove_of_le_castSucc _ _ hle, Fin.val_succ]
              have hpred : (a.succAbove j₂).pred (Fin.ne_zero_of_lt h2.1) = j₂ := by
                apply Fin.ext; simp [Fin.val_pred, hbval]
              have hsign : ((-1 : ℤ) ^ (a.1 + j₂.1)) =
                  -((-1 : ℤ) ^ (a.1 + (a.succAbove j₂).1)) := by
                have hadd : a.1 + (a.succAbove j₂).1 = a.1 + j₂.1 + 1 := by rw [hbval]; omega
                rw [hadd, pow_succ, mul_neg_one, neg_neg]
              rw [hsign]
              congr 1
              have hbr :
                  A.pairBracket (q1 A a c hac p j₂)
                    (q1 A a c hac p (c.pred (Fin.ne_zero_of_lt hac))) =
                  A.pairBracket (A.pairTwist (p (a.succAbove j₂))) (A.pairBracket (p a) (p c)) := by
                rw [q1_apply_ne hac p (ne_of_lt h1.1), q1_apply_self]
              have hupd :
                  Function.update (fun i ↦ A.pairTwist (q1 A a c hac p (j₂.succAbove i)))
                    ((c.pred (Fin.ne_zero_of_lt hac)).pred (Fin.ne_zero_of_lt h1.1))
                    (A.pairBracket (q1 A a c hac p j₂)
                      (q1 A a c hac p (c.pred (Fin.ne_zero_of_lt hac)))) =
                  Function.update
                    (fun i : Fin n ↦ A.pairTwist (A.pairTwist (p (a.succAbove
                      (((a.succAbove j₂).pred (Fin.ne_zero_of_lt h2.1)).succAbove i)))))
                    ((c.pred (Fin.ne_zero_of_lt hac)).pred (Fin.ne_zero_of_lt h1.1))
                    (A.pairBracket (A.pairTwist (p (a.succAbove j₂)))
                      (A.pairBracket (p a) (p c))) := by
                ext i
                by_cases hi : i = (c.pred (Fin.ne_zero_of_lt hac)).pred (Fin.ne_zero_of_lt h1.1)
                · subst hi; rw [Function.update_self, Function.update_self, hbr]
                · rw [Function.update_of_ne hi, Function.update_of_ne hi]
                  have hne : j₂.succAbove i ≠ c.pred (Fin.ne_zero_of_lt hac) := by
                    intro heq; apply hi
                    apply Fin.succAbove_right_injective (p := j₂)
                    rw [heq, succAbove_pred_of_lt h1.1]
                  rw [q1_apply_ne hac p hne, hpred]
              rw [hupd]
            · have h2 : ¬ (a < a.succAbove j₂ ∧ a.succAbove j₂ < c) := fun hh ↦ h1 (hcond.mpr hh)
              simp [h1, h2]
          · simp only [hac, ↓reduceDIte]
            symm
            refine Finset.sum_eq_zero fun j₂ _ ↦ ?_
            split_ifs with h
            · exact absurd (lt_trans h.1 h.2) hac
            · rfl
        _ = ∑ c : Fin (n + 2), ∑ b : Fin (n + 2),
              if hab : a < b then if hbc : b < c then
                (-((-1 : ℤ) ^ (a.1 + b.1))) • S a b c hab hbc
                  (A.pairBracket (A.pairTwist (p b)) (A.pairBracket (p a) (p c)))
              else 0 else 0 := by
          refine Finset.sum_congr rfl fun c _ ↦ ?_
          rw [← sum_fin_succAbove_eq a (fun b ↦
            if hab : a < b then if hbc : b < c then
              (-((-1 : ℤ) ^ (a.1 + b.1))) • S a b c hab hbc
                (A.pairBracket (A.pairTwist (p b)) (A.pairBracket (p a) (p c)))
            else 0 else 0) (by simp)]
          refine Finset.sum_congr rfl fun j₂ _ ↦ ?_
          by_cases h : a < a.succAbove j₂ ∧ a.succAbove j₂ < c
          · rw [dite_eq_left h, dite_eq_left h.1, dite_eq_left h.2]
          · rw [dite_eq_right h]
            by_cases h1 : a < a.succAbove j₂
            · by_cases h2 : a.succAbove j₂ < c
              · exact absurd ⟨h1, h2⟩ h
              · simp [h1, h2]
            · simp [h1]
        _ = ∑ b : Fin (n + 2), ∑ c : Fin (n + 2),
              if hab : a < b then if hbc : b < c then
                (-((-1 : ℤ) ^ (a.1 + b.1))) • S a b c hab hbc
                  (A.pairBracket (A.pairTwist (p b)) (A.pairBracket (p a) (p c)))
              else 0 else 0 := Finset.sum_comm
    have hP3 :
        o1I1RightLtSum A f.1 p z =
        ∑ a : Fin (n + 2), ∑ b : Fin (n + 2), ∑ c : Fin (n + 2),
          if hab : a < b then if hbc : b < c then
            ((-1 : ℤ) ^ (a.1 + b.1)) • S a b c hab hbc
              (A.pairBracket (A.pairTwist (p a)) (A.pairBracket (p b) (p c)))
          else 0 else 0 := by
      dsimp only [o1I1RightLtSum, o1I1RightTerm]
      calc
        _ = ∑ b : Fin (n + 2), ∑ c : Fin (n + 2), ∑ j₂ : Fin (n + 1),
              if h : b.succAbove j₂ < b ∧ b < c then
                ((-1 : ℤ) ^ ((b.succAbove j₂).1 + b.1)) • S (b.succAbove j₂) b c h.1 h.2
                  (A.pairBracket (A.pairTwist (p (b.succAbove j₂))) (A.pairBracket (p b) (p c)))
              else 0 := by
          refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun c _ ↦ ?_
          by_cases hbc : b < c
          · rw [dite_eq_left hbc]
            refine Finset.sum_congr rfl fun j₂ _ ↦ ?_
            have hcond : (j₂ < c.pred (Fin.ne_zero_of_lt hbc) ∧ j₂.1 < b.1) ↔
                (b.succAbove j₂ < b ∧ b < c) := by
              constructor
              · rintro ⟨_, h2⟩
                have hlt : j₂.castSucc < b := Fin.lt_def.mpr h2
                rw [Fin.succAbove_of_castSucc_lt _ _ hlt]
                exact ⟨hlt, hbc⟩
              · rintro ⟨h1, _⟩
                have hj₂b : j₂.1 < b.1 := by
                  by_contra hge
                  have hle : b ≤ j₂.castSucc := Fin.le_def.mpr (Nat.le_of_not_lt hge)
                  rw [Fin.succAbove_of_le_castSucc _ _ hle] at h1
                  have : b.1 ≤ j₂.1 := hle
                  have : j₂.1 + 1 < b.1 := h1
                  omega
                have h2 : j₂ < c.pred (Fin.ne_zero_of_lt hbc) := by
                  rw [Fin.lt_def, Fin.val_pred]
                  have : b.1 < c.1 := hbc
                  omega
                exact ⟨h2, hj₂b⟩
            by_cases h1 : j₂ < c.pred (Fin.ne_zero_of_lt hbc) ∧ j₂.1 < b.1
            · have h2 := hcond.mp h1
              rw [dite_eq_left h1, dite_eq_left h2]
              have hlt : j₂.castSucc < b := Fin.lt_def.mpr h1.2
              have haval : (b.succAbove j₂).1 = j₂.1 := by
                rw [Fin.succAbove_of_castSucc_lt _ _ hlt, Fin.val_castSucc]
              rw [haval, Nat.add_comm b.1 j₂.1]
              congr 1
              have hcast : j₂ = (b.pred (Fin.ne_zero_of_lt h2.1)).predAbove (b.succAbove j₂) := by
                have hle : b.succAbove j₂ ≤ (b.pred (Fin.ne_zero_of_lt h2.1)).castSucc := by
                  rw [Fin.le_def, Fin.val_castSucc, Fin.val_pred, haval]
                  have : j₂.1 < b.1 := h1.2
                  omega
                rw [Fin.predAbove_of_le_castSucc _ _ hle]
                apply Fin.ext; simp [Fin.coe_castPred, haval]
              have hbr :
                  A.pairBracket (q1 A b c hbc p j₂)
                    (q1 A b c hbc p (c.pred (Fin.ne_zero_of_lt hbc))) =
                  A.pairBracket (A.pairTwist (p (b.succAbove j₂))) (A.pairBracket (p b) (p c)) := by
                rw [q1_apply_ne hbc p (ne_of_lt h1.1), q1_apply_self]
              have hupd :
                  Function.update (fun i ↦ A.pairTwist (q1 A b c hbc p (j₂.succAbove i)))
                    ((c.pred (Fin.ne_zero_of_lt hbc)).pred (Fin.ne_zero_of_lt h1.1))
                    (A.pairBracket (q1 A b c hbc p j₂)
                      (q1 A b c hbc p (c.pred (Fin.ne_zero_of_lt hbc)))) =
                  Function.update
                    (fun i : Fin n ↦ A.pairTwist (A.pairTwist (p
                      ((b.succAbove j₂).succAbove
                        ((b.pred (Fin.ne_zero_of_lt h2.1)).succAbove i)))))
                    ((c.pred (Fin.ne_zero_of_lt hbc)).pred (Fin.ne_zero_of_lt h1.1))
                    (A.pairBracket (A.pairTwist (p (b.succAbove j₂)))
                      (A.pairBracket (p b) (p c))) := by
                ext i
                by_cases hi : i = (c.pred (Fin.ne_zero_of_lt hbc)).pred (Fin.ne_zero_of_lt h1.1)
                · subst hi; rw [Function.update_self, Function.update_self, hbr]
                · rw [Function.update_of_ne hi, Function.update_of_ne hi]
                  have hne : j₂.succAbove i ≠ c.pred (Fin.ne_zero_of_lt hbc) := by
                    intro heq; apply hi
                    apply Fin.succAbove_right_injective (p := j₂)
                    rw [heq, succAbove_pred_of_lt h1.1]
                  rw [q1_apply_ne hbc p hne]
                  have heqi := succAbove_succAbove_eq (b.succAbove j₂)
                    (b.pred (Fin.ne_zero_of_lt h2.1)) i
                  rw [succAbove_pred_of_lt h2.1, ← hcast] at heqi
                  rw [heqi]
              rw [hupd]
            · have h2 : ¬ (b.succAbove j₂ < b ∧ b < c) := fun hh ↦ h1 (hcond.mpr hh)
              rw [dite_eq_right h1, dite_eq_right h2]
          · rw [dite_eq_right hbc]
            symm
            refine Finset.sum_eq_zero fun j₂ _ ↦ ?_
            have h2 : ¬ (b.succAbove j₂ < b ∧ b < c) := fun hh ↦ hbc hh.2
            rw [dite_eq_right h2]
        _ = ∑ b : Fin (n + 2), ∑ c : Fin (n + 2), ∑ a : Fin (n + 2),
              if hab : a < b then if hbc : b < c then
                ((-1 : ℤ) ^ (a.1 + b.1)) • S a b c hab hbc
                  (A.pairBracket (A.pairTwist (p a)) (A.pairBracket (p b) (p c)))
              else 0 else 0 := by
          refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun c _ ↦ ?_
          rw [← sum_fin_succAbove_eq b (fun a ↦
            if hab : a < b then if hbc : b < c then
              ((-1 : ℤ) ^ (a.1 + b.1)) • S a b c hab hbc
                (A.pairBracket (A.pairTwist (p a)) (A.pairBracket (p b) (p c)))
            else 0 else 0) (by simp)]
          refine Finset.sum_congr rfl fun j₂ _ ↦ ?_
          by_cases h : b.succAbove j₂ < b ∧ b < c
          · rw [dite_eq_left h, dite_eq_left h.1, dite_eq_left h.2]
          · rw [dite_eq_right h]
            by_cases h1 : b.succAbove j₂ < b
            · by_cases h2 : b < c
              · exact absurd ⟨h1, h2⟩ h
              · simp [h1, h2]
            · simp [h1]
        _ = ∑ a : Fin (n + 2), ∑ b : Fin (n + 2), ∑ c : Fin (n + 2),
              if hab : a < b then if hbc : b < c then
                ((-1 : ℤ) ^ (a.1 + b.1)) • S a b c hab hbc
                  (A.pairBracket (A.pairTwist (p a)) (A.pairBracket (p b) (p c)))
              else 0 else 0 := by
          calc
            (∑ b : Fin (n + 2), ∑ c : Fin (n + 2), ∑ a : Fin (n + 2),
              if hab : a < b then if hbc : b < c then
                ((-1 : ℤ) ^ (a.1 + b.1)) • S a b c hab hbc
                  (A.pairBracket (A.pairTwist (p a)) (A.pairBracket (p b) (p c)))
              else 0 else 0)
            = ∑ b : Fin (n + 2), ∑ a : Fin (n + 2), ∑ c : Fin (n + 2),
                if hab : a < b then if hbc : b < c then
                  ((-1 : ℤ) ^ (a.1 + b.1)) • S a b c hab hbc
                    (A.pairBracket (A.pairTwist (p a)) (A.pairBracket (p b) (p c)))
                else 0 else 0 := Finset.sum_congr rfl fun b _ ↦ Finset.sum_comm
            _ = ∑ a : Fin (n + 2), ∑ b : Fin (n + 2), ∑ c : Fin (n + 2),
                if hab : a < b then if hbc : b < c then
                  ((-1 : ℤ) ^ (a.1 + b.1)) • S a b c hab hbc
                    (A.pairBracket (A.pairTwist (p a)) (A.pairBracket (p b) (p c)))
                else 0 else 0 := Finset.sum_comm
    rw [hP1, hP2, hP3]
  rw [hsplit]
  simp only [← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun a _ ↦ Finset.sum_eq_zero fun b _ ↦ Finset.sum_eq_zero fun c _ ↦ ?_
  by_cases hab : a < b
  · by_cases hbc : b < c
    · simp only [hab, hbc, ↓reduceDIte, S]
      rw [neg_smul, neg_smul, ← smul_neg, ← smul_neg, ← smul_add, ← smul_add]
      set base : Fin n → L ⊗[K] L := fun i ↦ A.pairTwist (A.pairTwist
        (p (a.succAbove ((b.pred (Fin.ne_zero_of_lt hab)).succAbove i))))
      set pos : Fin n :=
        (c.pred (Fin.ne_zero_of_lt (lt_trans hab hbc))).pred (hpos_ne a b c hab hbc)
      have hupd :
          (-f.1 (Function.update base pos
              (A.pairBracket (A.pairBracket (p a) (p b)) (A.pairTwist (p c))))
              (A.twist (A.twist z)) +
            -f.1 (Function.update base pos
              (A.pairBracket (A.pairTwist (p b)) (A.pairBracket (p a) (p c))))
              (A.twist (A.twist z)) +
            f.1 (Function.update base pos
              (A.pairBracket (A.pairTwist (p a)) (A.pairBracket (p b) (p c))))
              (A.twist (A.twist z))) =
          f.1 (Function.update base pos
              (-(A.pairBracket (A.pairBracket (p a) (p b)) (A.pairTwist (p c))) +
                (-(A.pairBracket (A.pairTwist (p b)) (A.pairBracket (p a) (p c))) +
                  A.pairBracket (A.pairTwist (p a)) (A.pairBracket (p b) (p c)))))
            (A.twist (A.twist z)) := by
        simp only [MultilinearMap.map_update_add, MultilinearMap.map_update_neg,
          LinearMap.add_apply, LinearMap.neg_apply, add_assoc]
      rw [hupd]
      have hid := A.pairBracket_homLeibniz (p a) (p b) (p c)
      have hzero : -(A.pairBracket (A.pairBracket (p a) (p b)) (A.pairTwist (p c))) +
          (-(A.pairBracket (A.pairTwist (p b)) (A.pairBracket (p a) (p c))) +
            A.pairBracket (A.pairTwist (p a)) (A.pairBracket (p b) (p c))) = 0 := by
        rw [hid]; abel
      rw [hzero, MultilinearMap.map_update_zero, LinearMap.zero_apply, smul_zero]
    · simp [hab, hbc]
  · simp [hab]

/-- Vanishing of Group A (`(O1, I1)`). -/
lemma groupA_eq_zero (M : ThreeHomLeibnizRep A V) {n : ℕ}
    (f : M.TensorCochainN n) (p : Fin (n + 2) → L ⊗[K] L) (z : L) :
    tO1I1 M f p z = 0 := by
  have hsplit : tO1I1 M f p z = o1I1OffSum A f.1 p z + o1I1DiagSum A f.1 p z := by
    simp only [tO1I1, o1I1OffSum, o1I1OffInner, o1I1DiagSum, o1I1SingleTerm,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j₁ _ ↦ Finset.sum_congr rfl fun k₁ _ ↦ ?_
    by_cases hjk₁ : j₁ < k₁
    · simp only [hjk₁, ↓reduceDIte, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j₂ _ ↦ Finset.sum_congr rfl fun k₂ _ ↦ ?_
      by_cases hjk₂ : j₂ < k₂
      · by_cases hd : j₂ = k₁.pred (Fin.ne_zero_of_lt hjk₁) ∨
            k₂ = k₁.pred (Fin.ne_zero_of_lt hjk₁)
        · rcases hd with h2 | h2
          · simp [h2]
          · simp [h2]
        · push Not at hd
          simp [hjk₂, hd.1, hd.2]
      · simp [hjk₂]
    · simp [hjk₁]
  rw [hsplit, tO1I1_off_eq, sum_o1I1OffTerm_eq_zero, tO1I1_diag_eq_zero, zero_add]

end DeltaSquaredZero

end ThreeHomLeibnizRep.CoboundarySq

end Papers.arxiv_2307_00961
