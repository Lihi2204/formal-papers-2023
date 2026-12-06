module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dmitry A. Pasechnyuk, Michael Persiianov,
   Pavel Dvurechensky, Alexander Gasnikov, "Algorithms for Euclidean-regularised Optimal
   Transport", arXiv:2307.00321 (v1), https://arxiv.org/abs/2307.00321. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_00321.Rounding

/-!
# Coordinate Linear Variance Reduction for Euclidean-Regularised Optimal Transport

Formalizes Section 3.5 (`main.tex:478-530`) of Pasechnyuk–Persiianov–Dvurechensky–Gasnikov
(`arXiv:2307.00321v1`): repaired Algorithm 6, a direct proof of Theorem 3.7 (`main.tex:515-519`,
Song et al. 2022 Corollary 1 for `b = 2`), and Theorem 3.8 (`main.tex:522-528`) for expected
`ε`-optimal unregularised optimal transport.

## Main declarations

* `clvrExpect`, `clvrCumWeight`, `clvrStepWeight`, `clvrWeight`, `clvrCumWeight_ge_quadratic`:
  finite Bernoulli(1/2) expectation and CLVR weight sequence.
* `CLVRIterate`, `clvrStep`, `clvrIter`, `clvrAvgPlan`: repaired Algorithm 6.
* `clvr_convergence_general`, `clvr_convergence`: Theorem 3.7 (`main.tex:515-519`).
* `approxOTClvr`, `approxOT_clvr_mem_transportPolytope`, `clvr_expected_eps_optimal`,
  `clvr_expected_eps_optimal_min`: rounded CLVR plan and Theorem 3.8 (`main.tex:522-528`).

## Formalization Notes

Algorithm 6 in `main.tex:482-512` has two indexing and scaling typos relative to
Song–Lin–Wright–Diakonikolas (2022, Algorithm 1): (1) lines 1 and 3–16 set
`A_0 = a_0 = 1 / (2 √(n + m))`, `q_{-1} = a_0 C`, compute `X_{k+1}` from `q_{k-1}` before
updating `q_k`, and write `A_{k+1} = A_k + a_k`; repaired here to `a_0 = 0`, `A_0 = 0`,
`q_{-1} = 0`, updating `q_k` with `a_{k+1} (C + A^T v_k) + 2 a_k (A^T v_k - A^T v_{k-1})` before
`X_{k+1}`, and `A_{k+1} = A_k + a_{k+1}`; (2) lines 6 and 8 write `2 γ a_k` instead of
`2 α a_{k+1}`.
-/

public section
noncomputable section
namespace Papers.arxiv_2307_00321
open scoped BigOperators Matrix.Norms.Frobenius RealInnerProductSpace
section Helpers

private lemma matrix_norm_sq_eq {ι κ : Type*} [Fintype ι] [Fintype κ] (M : Matrix ι κ ℝ) :
    ‖M‖ ^ 2 = ∑ i, ∑ j, (M i j) ^ 2 := by
  rw [← real_inner_self_eq_norm_sq M, Matrix.frobenius_real_inner_eq_sum_mul]; simp only [sq]
private lemma matrix_inner_add_left {ι κ : Type*} [Fintype ι] [Fintype κ] (A B C : Matrix ι κ ℝ) :
    ⟪A + B, C⟫ = ⟪A, C⟫ + ⟪B, C⟫ := by
  simp only [Matrix.frobenius_real_inner_eq_sum_mul, Matrix.add_apply, add_mul,
    Finset.sum_add_distrib]
private lemma matrix_inner_smul_left {ι κ : Type*} [Fintype ι] [Fintype κ]
    (c : ℝ) (A B : Matrix ι κ ℝ) : ⟪c • A, B⟫ = c * ⟪A, B⟫ := by
  simp only [Matrix.frobenius_real_inner_eq_sum_mul, Matrix.smul_apply, smul_eq_mul, mul_assoc,
    ← Finset.mul_sum]
private lemma vecLam_eq_apply {ι κ : Type*} (v : EuclideanSpace ℝ (ι ⊕ κ)) (i : ι) :
    vecLam v i = v (.inl i) := by
  rw [← pairToVec_apply_inl (vecLam v) (vecMu v) i, pairToVec_vecLam_vecMu]
private lemma vecMu_eq_apply {ι κ : Type*} (v : EuclideanSpace ℝ (ι ⊕ κ)) (j : κ) :
    vecMu v j = v (.inr j) := by
  rw [← pairToVec_apply_inr (vecLam v) (vecMu v) j, pairToVec_vecLam_vecMu]
private lemma vecLam_sub {ι κ : Type*} (u v : EuclideanSpace ℝ (ι ⊕ κ)) (i : ι) :
    vecLam (u - v) i = vecLam u i - vecLam v i := by simp only [vecLam_eq_apply, PiLp.sub_apply]
private lemma vecMu_sub {ι κ : Type*} (u v : EuclideanSpace ℝ (ι ⊕ κ)) (j : κ) :
    vecMu (u - v) j = vecMu u j - vecMu v j := by simp only [vecMu_eq_apply, PiLp.sub_apply]
private lemma pairToVec_ext {ι κ : Type*} {lam₁ lam₂ : ι → ℝ} {mu₁ mu₂ : κ → ℝ}
    (h1 : ∀ i, lam₁ i = lam₂ i) (h2 : ∀ j, mu₁ j = mu₂ j) :
    pairToVec lam₁ mu₁ = pairToVec lam₂ mu₂ := by
  ext x; cases x <;> simp [pairToVec_apply_inl, pairToVec_apply_inr, h1, h2]
private lemma inner_vec_eq {ι κ : Type*} [Fintype ι] [Fintype κ]
    (u v : EuclideanSpace ℝ (ι ⊕ κ)) :
    ⟪u, v⟫ = (∑ i, vecLam u i * vecLam v i) + ∑ j, vecMu u j * vecMu v j := by
  nth_rw 1 [← pairToVec_vecLam_vecMu u, ← pairToVec_vecLam_vecMu v]; rw [inner_pairToVec]
private lemma norm_sq_vec_eq {ι κ : Type*} [Fintype ι] [Fintype κ] (v : EuclideanSpace ℝ (ι ⊕ κ)) :
    ‖v‖ ^ 2 = (∑ i, (vecLam v i) ^ 2) + ∑ j, (vecMu v j) ^ 2 := by
  nth_rw 1 [← pairToVec_vecLam_vecMu v]; rw [norm_sq_pairToVec]

end Helpers

/-! ### Finite Bernoulli(1/2) probability space -/

section Expectation

/-- Uniform expectation of `f : (Fin K → Bool) → ℝ` over `K` independent fair coin flips. -/
def clvrExpect {K : ℕ} (f : (Fin K → Bool) → ℝ) : ℝ :=
  (∑ ω : Fin K → Bool, f ω) / (2 : ℝ) ^ K

theorem clvrExpect_def {K : ℕ} (f : (Fin K → Bool) → ℝ) :
    clvrExpect f = (∑ ω : Fin K → Bool, f ω) / (2 : ℝ) ^ K := (rfl)
@[simp] theorem clvrExpect_zero (f : (Fin 0 → Bool) → ℝ) : clvrExpect f = f Fin.elim0 := by
  rw [clvrExpect_def, pow_zero, div_one,
    show (Finset.univ : Finset (Fin 0 → Bool)) = {Fin.elim0} by ext ω; simp [funext_iff],
    Finset.sum_singleton]
@[simp] theorem clvrExpect_const {K : ℕ} (c : ℝ) : clvrExpect (K := K) (fun _ ↦ c) = c := by
  rw [clvrExpect_def, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
    Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
  exact mul_div_cancel_left₀ c (by positivity)
theorem clvrExpect_add {K : ℕ} (f g : (Fin K → Bool) → ℝ) :
    clvrExpect (fun ω ↦ f ω + g ω) = clvrExpect f + clvrExpect g := by
  simp only [clvrExpect_def, Finset.sum_add_distrib, add_div]
theorem clvrExpect_sub {K : ℕ} (f g : (Fin K → Bool) → ℝ) :
    clvrExpect (fun ω ↦ f ω - g ω) = clvrExpect f - clvrExpect g := by
  simp only [clvrExpect_def, Finset.sum_sub_distrib, sub_div]
theorem clvrExpect_mul_left {K : ℕ} (c : ℝ) (f : (Fin K → Bool) → ℝ) :
    clvrExpect (fun ω ↦ c * f ω) = c * clvrExpect f := by
  simp only [clvrExpect_def, ← Finset.mul_sum, mul_div_assoc]
theorem clvrExpect_sum {K : ℕ} {α : Type*} (s : Finset α) (f : α → (Fin K → Bool) → ℝ) :
    clvrExpect (fun ω ↦ ∑ i ∈ s, f i ω) = ∑ i ∈ s, clvrExpect (f i) := by
  simp only [clvrExpect_def, Finset.sum_comm (s := Finset.univ) (t := s), Finset.sum_div]
theorem clvrExpect_nonneg {K : ℕ} {f : (Fin K → Bool) → ℝ} (hf : ∀ ω, 0 ≤ f ω) :
    0 ≤ clvrExpect f := div_nonneg (Finset.sum_nonneg fun ω _ ↦ hf ω) (by positivity)
theorem clvrExpect_mono {K : ℕ} {f g : (Fin K → Bool) → ℝ} (h : ∀ ω, f ω ≤ g ω) :
    clvrExpect f ≤ clvrExpect g :=
  div_le_div_of_nonneg_right (Finset.sum_le_sum fun ω _ ↦ h ω) (by positivity)

/-- Equivalence splitting `Fin (k + 1) → Bool` into prefix `(Fin k → Bool)` and last bit `Bool`. -/
def finBoolSnocEquiv (k : ℕ) : (Fin k → Bool) × Bool ≃ (Fin (k + 1) → Bool) where
  toFun p := Fin.snoc p.1 p.2
  invFun ω := (Fin.init ω, ω (Fin.last k))
  left_inv p := by cases p with | mk xs b => ext i <;> simp
  right_inv ω := by ext i; cases i using Fin.lastCases <;> simp; rfl

/-- One-step prefix expansion of `clvrExpect` along the last coordinate via `Fin.snoc`. -/
theorem clvrExpect_snoc {k : ℕ} (f : (Fin (k + 1) → Bool) → ℝ) :
    clvrExpect f = (1 / 2 : ℝ) *
      (clvrExpect (fun ω ↦ f (Fin.snoc ω true)) +
       clvrExpect (fun ω ↦ f (Fin.snoc ω false))) := by
  rw [clvrExpect_def, clvrExpect_def, clvrExpect_def]
  have hsum : ∑ ω : Fin (k + 1) → Bool, f ω =
      ∑ p : (Fin k → Bool) × Bool, f (Fin.snoc p.1 p.2) :=
    (Fintype.sum_equiv (finBoolSnocEquiv k) (fun p ↦ f (Fin.snoc p.1 p.2)) f
      (fun _ ↦ rfl)).symm
  rw [hsum, Fintype.sum_prod_type, Finset.sum_comm, Fintype.sum_bool, pow_succ]; ring

/-- Conditional expectation identity at `k₀ : Fin K` when `g` is independent of `ω k₀`. -/
theorem clvrExpect_update_eq {K : ℕ} (k₀ : Fin K)
    (g : (Fin K → Bool) → Bool → ℝ)
    (hg : ∀ ω b, g (Function.update ω k₀ b) = g ω) :
    clvrExpect (fun ω ↦ g ω (ω k₀)) =
      (1 / 2 : ℝ) * (clvrExpect (fun ω ↦ g ω true) + clvrExpect (fun ω ↦ g ω false)) := by
  let σ : (Fin K → Bool) ≃ (Fin K → Bool) :=
    { toFun := fun ω ↦ Function.update ω k₀ (!(ω k₀))
      invFun := fun ω ↦ Function.update ω k₀ (!(ω k₀))
      left_inv := fun ω ↦ by simp
      right_inv := fun ω ↦ by simp }
  have hflip : ∑ ω : Fin K → Bool, g ω (ω k₀) = ∑ ω : Fin K → Bool, g ω (!(ω k₀)) :=
    Fintype.sum_equiv σ _ _ fun ω ↦ by dsimp [σ]; rw [hg, Function.update_self, Bool.not_not]
  have hpair : 2 * ∑ ω : Fin K → Bool, g ω (ω k₀) =
      (∑ ω : Fin K → Bool, g ω true) + ∑ ω : Fin K → Bool, g ω false := by
    calc 2 * ∑ ω : Fin K → Bool, g ω (ω k₀)
        = (∑ ω, g ω (ω k₀)) + ∑ ω, g ω (!(ω k₀)) := by linarith
      _ = ∑ ω, (g ω (ω k₀) + g ω (!(ω k₀))) := Finset.sum_add_distrib.symm
      _ = ∑ ω, (g ω true + g ω false) := Finset.sum_congr rfl fun ω _ ↦ by
          cases ω k₀ <;> simp [add_comm]
      _ = (∑ ω, g ω true) + ∑ ω, g ω false := Finset.sum_add_distrib
  have hdiv := congrArg (· / (2 : ℝ) ^ K) hpair
  rw [mul_div_assoc, add_div] at hdiv
  rw [clvrExpect_def, clvrExpect_def, clvrExpect_def]; linarith

/-- Extend a finite trajectory `ω : Fin K → Bool` to `ℕ → Bool` by padding with `false`. -/
def extendBool {K : ℕ} (ω : Fin K → Bool) (k : ℕ) : Bool :=
  if h : k < K then ω ⟨k, h⟩ else false

theorem extendBool_apply_lt {K : ℕ} (ω : Fin K → Bool) {k : ℕ} (hk : k < K) :
    extendBool ω k = ω ⟨k, hk⟩ := dite_eq_left hk

theorem extendBool_update_eq_of_ne {K : ℕ} (ω : Fin K → Bool) (k₀ : Fin K) (b : Bool)
    {j : ℕ} (hj : j ≠ k₀.1) :
    extendBool (Function.update ω k₀ b) j = extendBool ω j := by
  by_cases h : j < K
  · rw [extendBool_apply_lt _ h, extendBool_apply_lt _ h]
    exact Function.update_of_ne (fun (heq : (⟨j, h⟩ : Fin K) = k₀) ↦ hj (congrArg Fin.val heq)) b ω
  · simp [extendBool, h]

end Expectation

/-! ### Weight sequence and quadratic growth -/

section Weights

/-- Cumulative weight sequence `A_k` of repaired Algorithm 6 (`A_0 = 0`, `A_{k+1} = A_k + a_{k+1}`).
-/
def clvrCumWeight (ι κ : Type*) [Fintype ι] [Fintype κ] (γ α : ℝ) : ℕ → ℝ
  | 0 => 0
  | k + 1 =>
    let A := clvrCumWeight ι κ γ α k
    A + (1 / 4 : ℝ) *
      Real.sqrt ((1 + γ * A / α) / ((Fintype.card ι + Fintype.card κ : ℕ) : ℝ))

/-- Step weight `a_{k+1} = (1 / 4) * √((1 + γ A_k / α) / (n + m))` for step `k`. -/
def clvrStepWeight (ι κ : Type*) [Fintype ι] [Fintype κ] (γ α : ℝ) (k : ℕ) : ℝ :=
  (1 / 4 : ℝ) *
    Real.sqrt ((1 + γ * clvrCumWeight ι κ γ α k / α) /
      ((Fintype.card ι + Fintype.card κ : ℕ) : ℝ))

/-- Indexed step weight `a_k` with `a_0 = 0` and `a_{k+1} = clvrStepWeight k`. -/
def clvrWeight (ι κ : Type*) [Fintype ι] [Fintype κ] (γ α : ℝ) : ℕ → ℝ
  | 0 => 0
  | k + 1 => clvrStepWeight ι κ γ α k

@[simp] theorem clvrCumWeight_zero (ι κ : Type*) [Fintype ι] [Fintype κ] (γ α : ℝ) :
    clvrCumWeight ι κ γ α 0 = 0 := (rfl)
theorem clvrCumWeight_succ (ι κ : Type*) [Fintype ι] [Fintype κ] (γ α : ℝ) (k : ℕ) :
    clvrCumWeight ι κ γ α (k + 1) = clvrCumWeight ι κ γ α k + clvrStepWeight ι κ γ α k := (rfl)
theorem clvrStepWeight_def (ι κ : Type*) [Fintype ι] [Fintype κ] (γ α : ℝ) (k : ℕ) :
    clvrStepWeight ι κ γ α k = (1 / 4 : ℝ) *
      Real.sqrt ((1 + γ * clvrCumWeight ι κ γ α k / α) /
        ((Fintype.card ι + Fintype.card κ : ℕ) : ℝ)) := (rfl)
@[simp] theorem clvrWeight_zero (ι κ : Type*) [Fintype ι] [Fintype κ] (γ α : ℝ) :
    clvrWeight ι κ γ α 0 = 0 := (rfl)
@[simp] theorem clvrWeight_succ (ι κ : Type*) [Fintype ι] [Fintype κ] (γ α : ℝ) (k : ℕ) :
    clvrWeight ι κ γ α (k + 1) = clvrStepWeight ι κ γ α k := (rfl)
theorem clvrStepWeight_nonneg (ι κ : Type*) [Fintype ι] [Fintype κ] (γ α : ℝ) (k : ℕ) :
    0 ≤ clvrStepWeight ι κ γ α k := mul_nonneg (by norm_num) (Real.sqrt_nonneg _)

theorem clvrWeight_nonneg (ι κ : Type*) [Fintype ι] [Fintype κ] (γ α : ℝ) :
    ∀ k, 0 ≤ clvrWeight ι κ γ α k
  | 0 => le_rfl
  | k + 1 => clvrStepWeight_nonneg ι κ γ α k

theorem clvrCumWeight_nonneg (ι κ : Type*) [Fintype ι] [Fintype κ] (γ α : ℝ) :
    ∀ k, 0 ≤ clvrCumWeight ι κ γ α k
  | 0 => le_rfl
  | k + 1 => add_nonneg (clvrCumWeight_nonneg ι κ γ α k) (clvrStepWeight_nonneg ι κ γ α k)

theorem clvrCumWeight_mono (ι κ : Type*) [Fintype ι] [Fintype κ] (γ α : ℝ) :
    Monotone (clvrCumWeight ι κ γ α) :=
  monotone_nat_of_le_succ fun k ↦ le_add_of_nonneg_right (clvrStepWeight_nonneg ι κ γ α k)

theorem clvrStepWeight_pos (ι κ : Type*) [Fintype ι] [Fintype κ]
    {γ α : ℝ} (hγ : 0 ≤ γ) (hα : 0 < α) (hN : 0 < Fintype.card ι + Fintype.card κ) (k : ℕ) :
    0 < clvrStepWeight ι κ γ α k := by
  have hnn : 0 ≤ γ * clvrCumWeight ι κ γ α k / α :=
    div_nonneg (mul_nonneg hγ (clvrCumWeight_nonneg ι κ γ α k)) hα.le
  exact mul_pos (by norm_num) (Real.sqrt_pos.2 (div_pos (by linarith) (Nat.cast_pos.2 hN)))

theorem clvrCumWeight_pos (ι κ : Type*) [Fintype ι] [Fintype κ]
    {γ α : ℝ} (hγ : 0 ≤ γ) (hα : 0 < α) (hN : 0 < Fintype.card ι + Fintype.card κ)
    {K : ℕ} (hK : 0 < K) : 0 < clvrCumWeight ι κ γ α K := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hK.ne'
  exact add_pos_of_nonneg_of_pos (clvrCumWeight_nonneg ι κ γ α k)
    (clvrStepWeight_pos ι κ hγ hα hN k)

theorem sum_clvrStepWeight_eq_clvrCumWeight (ι κ : Type*) [Fintype ι] [Fintype κ]
    (γ α : ℝ) (K : ℕ) : ∑ k : Fin K, clvrStepWeight ι κ γ α k.1 = clvrCumWeight ι κ γ α K := by
  induction K with
  | zero => simp
  | succ k ih => simp [Fin.sum_univ_castSucc, ih, clvrCumWeight_succ]

theorem clvrStepWeight_sq_mul (ι κ : Type*) [Fintype ι] [Fintype κ]
    {γ α : ℝ} (hγ : 0 ≤ γ) (hα : 0 < α) (hN : 0 < Fintype.card ι + Fintype.card κ) (k : ℕ) :
    16 * α * ((Fintype.card ι + Fintype.card κ : ℕ) : ℝ) *
      (clvrStepWeight ι κ γ α k) ^ 2 = α + γ * clvrCumWeight ι κ γ α k := by
  have hden : (0 : ℝ) < (Fintype.card ι + Fintype.card κ : ℕ) := Nat.cast_pos.2 hN
  have harg : 0 ≤ (1 + γ * clvrCumWeight ι κ γ α k / α) /
      ((Fintype.card ι + Fintype.card κ : ℕ) : ℝ) :=
    div_nonneg (add_nonneg zero_le_one (div_nonneg (mul_nonneg hγ (clvrCumWeight_nonneg ι κ γ α k))
      hα.le)) hden.le
  rw [clvrStepWeight_def, mul_pow, Real.sq_sqrt harg]; field_simp [hα.ne', hden.ne']; ring

theorem four_mul_alpha_mul_clvrWeight_sq_le (ι κ : Type*) [Fintype ι] [Fintype κ]
    {γ α : ℝ} (hγ : 0 ≤ γ) (hα : 0 < α) (k : ℕ) :
    4 * α * ((Fintype.card ι + Fintype.card κ : ℕ) : ℝ) * (clvrWeight ι κ γ α k) ^ 2 ≤
      (α + γ * clvrCumWeight ι κ γ α k) / 2 := by
  have hnn : 0 ≤ α + γ * clvrCumWeight ι κ γ α k :=
    add_nonneg hα.le (mul_nonneg hγ (clvrCumWeight_nonneg ι κ γ α k))
  cases k with
  | zero => simp only [clvrWeight_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      mul_zero, clvrCumWeight_zero, add_zero]; linarith
  | succ k =>
    by_cases hN : Fintype.card ι + Fintype.card κ = 0
    · simp only [hN, Nat.cast_zero, mul_zero, zero_mul]; linarith
    · have hsq := clvrStepWeight_sq_mul ι κ hγ hα (Nat.pos_of_ne_zero hN) k
      have hmono := clvrCumWeight_mono ι κ γ α (Nat.le_succ k)
      rw [clvrWeight_succ] at *; nlinarith

/-- Quadratic lower bound `A_K ≥ (γ / (256 α (n + m))) K^2` whenever `γ ≤ 64 α √(n + m)`. -/
theorem clvrCumWeight_ge_quadratic (ι κ : Type*) [Fintype ι] [Fintype κ]
    {γ α : ℝ} (hγ : 0 < γ) (hα : 0 < α) (hN : 0 < Fintype.card ι + Fintype.card κ)
    (hstep : γ ≤ 64 * α * Real.sqrt ((Fintype.card ι + Fintype.card κ : ℕ) : ℝ)) (K : ℕ) :
    (γ / (256 * α * ((Fintype.card ι + Fintype.card κ : ℕ) : ℝ))) * (K : ℝ) ^ 2 ≤
      clvrCumWeight ι κ γ α K := by
  set N : ℝ := ((Fintype.card ι + Fintype.card κ : ℕ) : ℝ)
  have hNpos : 0 < N := Nat.cast_pos.2 hN
  set c : ℝ := γ / (256 * α * N)
  have hc_pos : 0 < c := div_pos hγ (by positivity)
  have hc_le : c ≤ 1 / (4 * Real.sqrt N) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hsq : Real.sqrt N * Real.sqrt N = N := Real.mul_self_sqrt hNpos.le
    nlinarith [Real.sqrt_pos.2 hNpos]
  have hc_sq : c ^ 2 ≤ 1 / (16 * N) := by
    have h1 := pow_le_pow_left₀ hc_pos.le hc_le 2
    simp only [div_pow, one_pow, mul_pow, Real.sq_sqrt hNpos.le] at h1; linarith
  have hcross : (1 / (16 * N)) * (γ / α) * c = 16 * c ^ 2 := by
    dsimp [c]; field_simp [hα.ne', hNpos.ne']; ring
  induction K with
  | zero => simp
  | succ k ih =>
    rw [clvrCumWeight_succ]
    have ha_sq : (c * (2 * (k : ℝ) + 1)) ^ 2 ≤ (clvrStepWeight ι κ γ α k) ^ 2 := by
      have harg : 0 ≤ (1 + γ * clvrCumWeight ι κ γ α k / α) / N :=
        div_nonneg (add_nonneg zero_le_one (div_nonneg (mul_nonneg hγ.le
          (clvrCumWeight_nonneg ι κ γ α k)) hα.le)) hNpos.le
      change _ ≤ ((1 / 4 : ℝ) * Real.sqrt ((1 + γ * clvrCumWeight ι κ γ α k / α) / N)) ^ 2
      rw [mul_pow, mul_pow, Real.sq_sqrt harg]
      have hmul : (γ / α) * (c * (k : ℝ) ^ 2) ≤ γ * clvrCumWeight ι κ γ α k / α := by
        rw [div_mul_eq_mul_div]
        exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ih hγ.le) hα.le
      have hk2 : 4 * (k : ℝ) ≤ 12 * (k : ℝ) ^ 2 := by
        cases k with
        | zero => simp
        | succ m =>
          have hm : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos m
          nlinarith
      have hpoly : c ^ 2 * (2 * (k : ℝ) + 1) ^ 2 ≤ c ^ 2 + 16 * c ^ 2 * (k : ℝ) ^ 2 := by
        nlinarith [sq_nonneg c]
      have hcross' : (1 / (16 * N)) * (γ / α) * c * (k : ℝ) ^ 2 = 16 * c ^ 2 * (k : ℝ) ^ 2 := by
        linear_combination hcross * (k : ℝ) ^ 2
      calc c ^ 2 * (2 * (k : ℝ) + 1) ^ 2
          ≤ c ^ 2 + 16 * c ^ 2 * (k : ℝ) ^ 2 := hpoly
        _ ≤ 1 / (16 * N) + (1 / (16 * N)) * (γ / α) * c * (k : ℝ) ^ 2 := by linarith
        _ = (1 / (16 * N)) * (1 + (γ / α) * (c * (k : ℝ) ^ 2)) := by ring
        _ ≤ (1 / (16 * N)) * (1 + γ * clvrCumWeight ι κ γ α k / α) :=
            mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        _ = (1 / 4 : ℝ) ^ 2 * ((1 + γ * clvrCumWeight ι κ γ α k / α) / N) := by ring
    have ha_le : c * (2 * (k : ℝ) + 1) ≤ clvrStepWeight ι κ γ α k := by
      nlinarith [mul_nonneg hc_pos.le (by positivity : 0 ≤ 2 * (k : ℝ) + 1),
        clvrStepWeight_nonneg ι κ γ α k]
    push_cast; nlinarith

end Weights

/-! ### Repaired Algorithm 6: dual adjoint, block projections, and iterates -/

section DualOperators

variable {ι κ : Type*}

/-- Adjoint marginal matrix `(A^T v)_{ij} = λ_i + μ_j` for `v = (λ, μ)`. -/
def zMat (v : EuclideanSpace ℝ (ι ⊕ κ)) : Matrix ι κ ℝ :=
  Matrix.of fun i j ↦ vecLam v i + vecMu v j

theorem zMat_def (v : EuclideanSpace ℝ (ι ⊕ κ)) :
    zMat v = Matrix.of fun i j ↦ vecLam v i + vecMu v j := (rfl)

@[simp] theorem zMat_apply (v : EuclideanSpace ℝ (ι ⊕ κ)) (i : ι) (j : κ) :
    zMat v i j = vecLam v i + vecMu v j := by rfl

theorem zMat_sub (u v : EuclideanSpace ℝ (ι ⊕ κ)) : zMat (u - v) = zMat u - zMat v := by
  ext i j; simp only [zMat_apply, Matrix.sub_apply, vecLam_sub, vecMu_sub]; ring

theorem inner_zMat_eq [Fintype ι] [Fintype κ]
    (v : EuclideanSpace ℝ (ι ⊕ κ)) (X : Matrix ι κ ℝ) : ⟪zMat v, X⟫ = ⟪v, margOp X⟫ := by
  rw [Matrix.frobenius_real_inner_eq_sum_mul, inner_vec_eq]
  simp only [zMat_apply, vecLam_eq_apply, vecMu_eq_apply, margOp_apply_inl, margOp_apply_inr,
    add_mul, Finset.sum_add_distrib, Finset.mul_sum]
  congr 1; exact Finset.sum_comm

/-- Block coordinate projection onto `λ` (`true`) or `μ` (`false`) in `EuclideanSpace ℝ (ι ⊕ κ)`.
-/
def blockProj (ξ : Bool) (w : EuclideanSpace ℝ (ι ⊕ κ)) : EuclideanSpace ℝ (ι ⊕ κ) :=
  if ξ then pairToVec (vecLam w) 0 else pairToVec 0 (vecMu w)

@[simp] theorem blockProj_true (w : EuclideanSpace ℝ (ι ⊕ κ)) :
    blockProj true w = pairToVec (vecLam w) 0 := (rfl)

@[simp] theorem blockProj_false (w : EuclideanSpace ℝ (ι ⊕ κ)) :
    blockProj false w = pairToVec 0 (vecMu w) := (rfl)

theorem blockProj_true_add_false (w : EuclideanSpace ℝ (ι ⊕ κ)) :
    blockProj true w + blockProj false w = w := by
  rw [blockProj_true, blockProj_false, pairToVec_add]
  convert pairToVec_vecLam_vecMu w using 2 <;> (funext _; simp)

theorem inner_blockProj_left [Fintype ι] [Fintype κ]
    (ξ : Bool) (w z : EuclideanSpace ℝ (ι ⊕ κ)) : ⟪blockProj ξ w, z⟫ = ⟪w, blockProj ξ z⟫ := by
  cases ξ <;> simp [inner_vec_eq, vecLam_pairToVec, vecMu_pairToVec]

theorem inner_blockProj_self [Fintype ι] [Fintype κ]
    (ξ : Bool) (w : EuclideanSpace ℝ (ι ⊕ κ)) : ⟪blockProj ξ w, w⟫ = ‖blockProj ξ w‖ ^ 2 := by
  cases ξ <;> simp [inner_vec_eq, norm_sq_vec_eq, vecLam_pairToVec, vecMu_pairToVec] <;>
    simp only [sq]

theorem norm_sq_blockProj_true_add_false [Fintype ι] [Fintype κ] (w : EuclideanSpace ℝ (ι ⊕ κ)) :
    ‖blockProj true w‖ ^ 2 + ‖blockProj false w‖ ^ 2 = ‖w‖ ^ 2 := by
  simp [norm_sq_vec_eq, vecLam_pairToVec, vecMu_pairToVec]

theorem norm_sq_blockProj_le [Fintype ι] [Fintype κ]
    (ξ : Bool) (w : EuclideanSpace ℝ (ι ⊕ κ)) : ‖blockProj ξ w‖ ^ 2 ≤ ‖w‖ ^ 2 := by
  have h := norm_sq_blockProj_true_add_false w
  cases ξ <;> nlinarith [sq_nonneg ‖blockProj true w‖, sq_nonneg ‖blockProj false w‖]

theorem norm_sq_sub_two_smul_blockProj [Fintype ι] [Fintype κ]
    (ξ : Bool) (w : EuclideanSpace ℝ (ι ⊕ κ)) : ‖w - (2 : ℝ) • blockProj ξ w‖ ^ 2 = ‖w‖ ^ 2 := by
  cases ξ
  · have hvec : w - (2 : ℝ) • blockProj false w = pairToVec (vecLam w) (fun j ↦ -vecMu w j) :=
      (pairToVec_vecLam_vecMu _).symm.trans (pairToVec_ext (fun _ ↦ by simp [vecLam_eq_apply])
        (fun _ ↦ by simp [vecMu_eq_apply]; ring))
    rw [hvec, norm_sq_pairToVec, norm_sq_vec_eq]; simp
  · have hvec : w - (2 : ℝ) • blockProj true w = pairToVec (fun i ↦ -vecLam w i) (vecMu w) :=
      (pairToVec_vecLam_vecMu _).symm.trans (pairToVec_ext
        (fun _ ↦ by simp [vecLam_eq_apply]; ring) (fun _ ↦ by simp [vecMu_eq_apply]))
    rw [hvec, norm_sq_pairToVec, norm_sq_vec_eq]; simp

end DualOperators

section ProxSubproblem

variable {ι κ : Type*}

/-- Uniform initial transport matrix `X_0 = {1 / (card ι * card κ)}` used by Algorithm 6. -/
def clvrInitPlan (ι κ : Type*) [Fintype ι] [Fintype κ] : Matrix ι κ ℝ :=
  Matrix.of fun _ _ ↦ 1 / ((Fintype.card ι * Fintype.card κ : ℕ) : ℝ)

theorem clvrInitPlan_def (ι κ : Type*) [Fintype ι] [Fintype κ] :
    clvrInitPlan ι κ = Matrix.of fun _ _ ↦ 1 / ((Fintype.card ι * Fintype.card κ : ℕ) : ℝ) := (rfl)

theorem norm_sq_clvrInitPlan_sub_le [Fintype ι] [Fintype κ] {a : ι → ℝ} {b : κ → ℝ}
    (ha : isSimplexVec a) (hb : isSimplexVec b) {X : Matrix ι κ ℝ}
    (hX : X ∈ Matrix.transportPolytope a b) : ‖X - clvrInitPlan ι κ‖ ^ 2 ≤ 1 := by
  have : Nonempty ι := ha.nonempty; have : Nonempty κ := hb.nonempty
  set nm : ℝ := ((Fintype.card ι * Fintype.card κ : ℕ) : ℝ)
  have hnm : 0 < nm := Nat.cast_pos.2 (Nat.mul_pos Fintype.card_pos Fintype.card_pos)
  have hsumX := sum_sum_of_mem_transportPolytope ha hX
  have hsqX := sum_sq_le_one_of_mem_transportPolytope ha hX
  rw [matrix_norm_sq_eq]
  have hexp : ∑ i : ι, ∑ j : κ, ((X - clvrInitPlan ι κ) i j) ^ 2 =
      (∑ i, ∑ j, (X i j) ^ 2) - 2 * (1 / nm) * (∑ i, ∑ j, X i j) + nm * (1 / nm) ^ 2 := by
    have hpt : ∀ i j, ((X - clvrInitPlan ι κ) i j) ^ 2 =
        (X i j) ^ 2 - 2 * (1 / nm) * X i j + (1 / nm) ^ 2 := fun i j ↦ by
      simp only [Matrix.sub_apply, clvrInitPlan_def, Matrix.of_apply, nm]; ring
    simp only [hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Nat.cast_mul, nm]; ring
  rw [hexp, hsumX]
  have hid : nm * (1 / nm) ^ 2 - 2 * (1 / nm) * 1 = -(1 / nm) := by field_simp [hnm.ne']; ring
  linarith [show 0 ≤ 1 / nm by positivity]

/-- Primal dual-averaging subproblem objective `ψ(X) = (α/2) ‖X - X₀‖² + (γ A/2) ‖X‖² + ⟨Q, X⟩`.
-/
def clvrProxObj [Fintype ι] [Fintype κ] (α γ A : ℝ) (X₀ Q X : Matrix ι κ ℝ) : ℝ :=
  (α / 2) * ‖X - X₀‖ ^ 2 + (γ / 2) * A * ‖X‖ ^ 2 + ⟪Q, X⟫

theorem clvrProxObj_def [Fintype ι] [Fintype κ] (α γ A : ℝ) (X₀ Q X : Matrix ι κ ℝ) :
    clvrProxObj α γ A X₀ Q X = (α / 2) * ‖X - X₀‖ ^ 2 + (γ / 2) * A * ‖X‖ ^ 2 + ⟪Q, X⟫ := (rfl)

/-- Exact closed-form minimizer `[α X₀ - Q]_+ / (α + γ A)` of `clvrProxObj` over nonnegative
matrices. -/
def clvrProxMin (α γ A : ℝ) (X₀ Q : Matrix ι κ ℝ) : Matrix ι κ ℝ :=
  Matrix.of fun i j ↦ max 0 (α * X₀ i j - Q i j) / (α + γ * A)

theorem clvrProxMin_def (α γ A : ℝ) (X₀ Q : Matrix ι κ ℝ) :
    clvrProxMin α γ A X₀ Q = Matrix.of fun i j ↦ max 0 (α * X₀ i j - Q i j) / (α + γ * A) := (rfl)

theorem clvrProxMin_nonneg {α γ A : ℝ} (hα : 0 < α) (hγ : 0 ≤ γ) (hA : 0 ≤ A)
    (X₀ Q : Matrix ι κ ℝ) (i : ι) (j : κ) : 0 ≤ clvrProxMin α γ A X₀ Q i j := by
  rw [clvrProxMin_def, Matrix.of_apply]; exact div_nonneg (le_max_left _ _) (by nlinarith)

theorem clvrProxObj_sub_clvrProxMin_ge [Fintype ι] [Fintype κ] {α γ A : ℝ} (hα : 0 < α)
    (hγ : 0 ≤ γ) (hA : 0 ≤ A) (X₀ Q : Matrix ι κ ℝ) {Y : Matrix ι κ ℝ} (hY : ∀ i j, 0 ≤ Y i j) :
    ((α + γ * A) / 2) * ‖Y - clvrProxMin α γ A X₀ Q‖ ^ 2 ≤
      clvrProxObj α γ A X₀ Q Y - clvrProxObj α γ A X₀ Q (clvrProxMin α γ A X₀ Q) := by
  set X := clvrProxMin α γ A X₀ Q
  have hτ : 0 < α + γ * A := by nlinarith
  have hid : clvrProxObj α γ A X₀ Q Y - clvrProxObj α γ A X₀ Q X -
      ((α + γ * A) / 2) * ‖Y - X‖ ^ 2 =
      ∑ i, ∑ j, (Y i j - X i j) * ((α + γ * A) * X i j - (α * X₀ i j - Q i j)) := by
    simp only [clvrProxObj_def, matrix_norm_sq_eq, Matrix.frobenius_real_inner_eq_sum_mul,
      Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
      simp only [Matrix.sub_apply]; ring
  have hnn : 0 ≤ ∑ i, ∑ j, (Y i j - X i j) * ((α + γ * A) * X i j - (α * X₀ i j - Q i j)) := by
    refine Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ ?_
    change 0 ≤ (Y i j - max 0 (α * X₀ i j - Q i j) / (α + γ * A)) *
      ((α + γ * A) * (max 0 (α * X₀ i j - Q i j) / (α + γ * A)) - (α * X₀ i j - Q i j))
    rcases le_total 0 (α * X₀ i j - Q i j) with hs | hs
    · rw [max_eq_right hs, mul_div_cancel₀ _ hτ.ne', sub_self, mul_zero]
    · rw [max_eq_left hs, zero_div, mul_zero, sub_zero, zero_sub]
      exact mul_nonneg (hY i j) (neg_nonneg.2 hs)
  linarith

theorem clvrProxObj_zero_sub_ge [Fintype ι] [Fintype κ] (α γ : ℝ) (X₀ Y : Matrix ι κ ℝ) :
    ((α + γ * 0) / 2) * ‖Y - X₀‖ ^ 2 ≤
      clvrProxObj α γ 0 X₀ 0 Y - clvrProxObj α γ 0 X₀ 0 X₀ := by
  simp only [clvrProxObj_def, mul_zero, zero_mul, sub_self, norm_zero, ne_eq,
    OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero, inner_zero_left]
  ring_nf; exact le_rfl

end ProxSubproblem

section Algorithm6

variable {ι κ : Type*}

/-- Primal-dual state tuple `(x, qPrev, v, vPrev)` maintained by repaired Algorithm 6. -/
@[ext]
structure CLVRIterate (ι κ : Type*) where
  /-- Current primal matrix `X_k`. -/
  x : Matrix ι κ ℝ
  /-- Accumulated dual-averaging matrix `q_{k-1}`. -/
  qPrev : Matrix ι κ ℝ
  /-- Current dual vector `v_k = (λ_k, μ_k)`. -/
  v : EuclideanSpace ℝ (ι ⊕ κ)
  /-- Previous dual vector `v_{k-1} = (λ_{k-1}, μ_{k-1})`. -/
  vPrev : EuclideanSpace ℝ (ι ⊕ κ)

/-- Repaired dual-averaging accumulation `q_k` at step `k` from iterate `s`. -/
def clvrNextQ [Fintype ι] [Fintype κ] (C : Matrix ι κ ℝ) (γ α : ℝ) (k : ℕ)
    (s : CLVRIterate ι κ) : Matrix ι κ ℝ :=
  s.qPrev + clvrStepWeight ι κ γ α k • (C + zMat s.v) +
    (2 * clvrWeight ι κ γ α k) • (zMat s.v - zMat s.vPrev)

/-- Primal iterate `X_{k+1}` at step `k` from iterate `s` (independent of `ξ_k`). -/
def clvrNextX [Fintype ι] [Fintype κ] (C : Matrix ι κ ℝ) (γ α : ℝ) (X₀ : Matrix ι κ ℝ)
    (k : ℕ) (s : CLVRIterate ι κ) : Matrix ι κ ℝ :=
  clvrProxMin α γ (clvrCumWeight ι κ γ α (k + 1)) X₀ (clvrNextQ C γ α k s)

/-- One randomized coordinate step of repaired Algorithm 6 at iteration `k` with bit `ξ`. -/
def clvrStep [Fintype ι] [Fintype κ] (C : Matrix ι κ ℝ) (γ α : ℝ) (a : ι → ℝ) (b : κ → ℝ)
    (X₀ : Matrix ι κ ℝ) (k : ℕ) (ξ : Bool) (s : CLVRIterate ι κ) : CLVRIterate ι κ :=
  let qCurr := clvrNextQ C γ α k s
  let xNext := clvrNextX C γ α X₀ k s
  let rNext := margOp xNext - pairToVec a b
  let vNext := s.v + (2 * α * clvrStepWeight ι κ γ α k) • blockProj ξ rNext
  { x := xNext, qPrev := qCurr, v := vNext, vPrev := s.v }

/-- Trajectory of iterates generated by repaired Algorithm 6 along `ω : ℕ → Bool`. -/
def clvrIter [Fintype ι] [Fintype κ] (C : Matrix ι κ ℝ) (γ α : ℝ) (a : ι → ℝ) (b : κ → ℝ)
    (X₀ : Matrix ι κ ℝ) (ω : ℕ → Bool) : ℕ → CLVRIterate ι κ
  | 0 => { x := X₀, qPrev := 0, v := 0, vPrev := 0 }
  | k + 1 => clvrStep C γ α a b X₀ k (ω k) (clvrIter C γ α a b X₀ ω k)

/-- Ghost dual sequence `u_k` (`u_0 = 0`, `u_{k+1} = u_k + α a_{k+1} (r_{k+1} - 2 Π_{ξ_k} r_{k+1})`)
for path-dependent test vectors. -/
def clvrGhostIter [Fintype ι] [Fintype κ] (C : Matrix ι κ ℝ) (γ α : ℝ) (a : ι → ℝ) (b : κ → ℝ)
    (X₀ : Matrix ι κ ℝ) (ω : ℕ → Bool) : ℕ → EuclideanSpace ℝ (ι ⊕ κ)
  | 0 => 0
  | k + 1 =>
    let rNext := margOp (clvrNextX C γ α X₀ k (clvrIter C γ α a b X₀ ω k)) - pairToVec a b
    clvrGhostIter C γ α a b X₀ ω k +
      (α * clvrStepWeight ι κ γ α k) • (rNext - (2 : ℝ) • blockProj (ω k) rNext)

/-- Weighted averaged primal transport plan `\widetilde{X}_K` after `K` steps of Algorithm 6. -/
def clvrAvgPlan [Fintype ι] [Fintype κ] (C : Matrix ι κ ℝ) (γ α : ℝ) (a : ι → ℝ) (b : κ → ℝ)
    (X₀ : Matrix ι κ ℝ) (K : ℕ) (ω : Fin K → Bool) : Matrix ι κ ℝ :=
  (1 / clvrCumWeight ι κ γ α K) •
    ∑ k : Fin K, clvrStepWeight ι κ γ α k.1 •
      (clvrIter C γ α a b X₀ (extendBool ω) (k.1 + 1)).x

theorem clvrAvgPlan_def [Fintype ι] [Fintype κ] (C : Matrix ι κ ℝ) (γ α : ℝ) (a : ι → ℝ)
    (b : κ → ℝ) (X₀ : Matrix ι κ ℝ) (K : ℕ) (ω : Fin K → Bool) :
    clvrAvgPlan C γ α a b X₀ K ω =
      (1 / clvrCumWeight ι κ γ α K) •
        ∑ k : Fin K, clvrStepWeight ι κ γ α k.1 •
          (clvrIter C γ α a b X₀ (extendBool ω) (k.1 + 1)).x := (rfl)

theorem clvrIter_zero_x [Fintype ι] [Fintype κ] (C : Matrix ι κ ℝ) (γ α : ℝ) (a : ι → ℝ)
    (b : κ → ℝ) (X₀ : Matrix ι κ ℝ) (ω : ℕ → Bool) : (clvrIter C γ α a b X₀ ω 0).x = X₀ := (rfl)
theorem clvrIter_zero_qPrev [Fintype ι] [Fintype κ] (C : Matrix ι κ ℝ) (γ α : ℝ) (a : ι → ℝ)
    (b : κ → ℝ) (X₀ : Matrix ι κ ℝ) (ω : ℕ → Bool) : (clvrIter C γ α a b X₀ ω 0).qPrev = 0 := (rfl)
theorem clvrIter_zero_v [Fintype ι] [Fintype κ] (C : Matrix ι κ ℝ) (γ α : ℝ) (a : ι → ℝ)
    (b : κ → ℝ) (X₀ : Matrix ι κ ℝ) (ω : ℕ → Bool) : (clvrIter C γ α a b X₀ ω 0).v = 0 := (rfl)
theorem clvrIter_succ_x [Fintype ι] [Fintype κ] (C : Matrix ι κ ℝ) (γ α : ℝ) (a : ι → ℝ)
    (b : κ → ℝ) (X₀ : Matrix ι κ ℝ) (ω : ℕ → Bool) (k : ℕ) :
    (clvrIter C γ α a b X₀ ω (k + 1)).x = clvrNextX C γ α X₀ k (clvrIter C γ α a b X₀ ω k) := (rfl)

theorem clvrIter_succ_x_nonneg [Fintype ι] [Fintype κ] (C : Matrix ι κ ℝ) {γ α : ℝ}
    (hγ : 0 ≤ γ) (hα : 0 < α) (a : ι → ℝ) (b : κ → ℝ) (X₀ : Matrix ι κ ℝ)
    (ω : ℕ → Bool) (k : ℕ) (i : ι) (j : κ) : 0 ≤ (clvrIter C γ α a b X₀ ω (k + 1)).x i j :=
  clvrProxMin_nonneg hα hγ (clvrCumWeight_nonneg ι κ γ α (k + 1)) _ _ i j

/-- Entrywise nonnegativity of the averaged primal plan `clvrAvgPlan`. -/
theorem clvrAvgPlan_nonneg [Fintype ι] [Fintype κ] (C : Matrix ι κ ℝ) {γ α : ℝ}
    (hγ : 0 ≤ γ) (hα : 0 < α) (a : ι → ℝ) (b : κ → ℝ) (X₀ : Matrix ι κ ℝ)
    (K : ℕ) (ω : Fin K → Bool) (i : ι) (j : κ) : 0 ≤ clvrAvgPlan C γ α a b X₀ K ω i j := by
  rw [clvrAvgPlan_def, Matrix.smul_apply, smul_eq_mul]
  refine mul_nonneg (div_nonneg zero_le_one (clvrCumWeight_nonneg ι κ γ α K)) ?_
  rw [Matrix.sum_apply]; refine Finset.sum_nonneg fun k _ ↦ ?_
  rw [Matrix.smul_apply, smul_eq_mul]
  exact mul_nonneg (clvrStepWeight_nonneg ι κ γ α k.1)
    (clvrIter_succ_x_nonneg C hγ hα a b X₀ (extendBool ω) k.1 i j)

theorem clvrIter_congr [Fintype ι] [Fintype κ] (C : Matrix ι κ ℝ) (γ α : ℝ) (a : ι → ℝ)
    (b : κ → ℝ) (X₀ : Matrix ι κ ℝ) {k : ℕ} {ω₁ ω₂ : ℕ → Bool} (h : ∀ j < k, ω₁ j = ω₂ j) :
    clvrIter C γ α a b X₀ ω₁ k = clvrIter C γ α a b X₀ ω₂ k := by
  induction k with
  | zero => rfl
  | succ m ih =>
    change clvrStep C γ α a b X₀ m (ω₁ m) _ = clvrStep C γ α a b X₀ m (ω₂ m) _
    rw [ih fun j hj ↦ h j (Nat.lt_succ_of_lt hj), h m (Nat.lt_succ_self m)]

theorem clvrGhostIter_congr [Fintype ι] [Fintype κ] (C : Matrix ι κ ℝ) (γ α : ℝ) (a : ι → ℝ)
    (b : κ → ℝ) (X₀ : Matrix ι κ ℝ) {k : ℕ} {ω₁ ω₂ : ℕ → Bool} (h : ∀ j < k, ω₁ j = ω₂ j) :
    clvrGhostIter C γ α a b X₀ ω₁ k = clvrGhostIter C γ α a b X₀ ω₂ k := by
  induction k with
  | zero => rfl
  | succ m ih =>
    have hit := clvrIter_congr C γ α a b X₀ (k := m) fun j hj ↦ h j (Nat.lt_succ_of_lt hj)
    change clvrGhostIter C γ α a b X₀ ω₁ m + _ = clvrGhostIter C γ α a b X₀ ω₂ m + _
    rw [ih fun j hj ↦ h j (Nat.lt_succ_of_lt hj), hit, h m (Nat.lt_succ_self m)]

end Algorithm6

/-! ### Direct convergence proof (Song et al. 2022, Corollary 1 for `b = 2`) -/

section Convergence

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- Pathwise primal dual-averaging telescoping bound for any `X* ≥ 0` with `A[X*] = B`. -/
private lemma clvr_primal_telescope (C : Matrix ι κ ℝ) {γ α : ℝ} (hγ : 0 ≤ γ) (hα : 0 < α)
    (a : ι → ℝ) (b : κ → ℝ) (X₀ : Matrix ι κ ℝ) (ω : ℕ → Bool) (K : ℕ)
    {XStar : Matrix ι κ ℝ} (hXnn : ∀ i j, 0 ≤ XStar i j)
    (hXmarg : margOp XStar = pairToVec a b) :
    (∑ k ∈ Finset.range K, clvrWeight ι κ γ α (k + 1) *
        (regObj C γ (clvrIter C γ α a b X₀ ω (k + 1)).x - regObj C γ XStar)) +
      (∑ k ∈ Finset.range K, ((α + γ * clvrCumWeight ι κ γ α k) / 2) *
        ‖(clvrIter C γ α a b X₀ ω (k + 1)).x - (clvrIter C γ α a b X₀ ω k).x‖ ^ 2) +
      ((α + γ * clvrCumWeight ι κ γ α K) / 2) * ‖XStar - (clvrIter C γ α a b X₀ ω K).x‖ ^ 2 ≤
      (α / 2) * ‖XStar - X₀‖ ^ 2 -
        (∑ k ∈ Finset.range K, clvrWeight ι κ γ α (k + 1) *
          ⟪(clvrIter C γ α a b X₀ ω k).v,
            margOp (clvrIter C γ α a b X₀ ω (k + 1)).x - pairToVec a b⟫) -
        ∑ k ∈ Finset.range K, (2 * clvrWeight ι κ γ α k) *
          ⟪(clvrIter C γ α a b X₀ ω k).v - (clvrIter C γ α a b X₀ ω k).vPrev,
            margOp (clvrIter C γ α a b X₀ ω (k + 1)).x - pairToVec a b⟫ := by
  let s := clvrIter C γ α a b X₀ ω; let r := fun k ↦ margOp (s k).x - pairToVec a b
  let φ : ℕ → Matrix ι κ ℝ → ℝ := fun k X ↦
    clvrProxObj α γ (clvrCumWeight ι κ γ α k) X₀ (s k).qPrev X
  have hdiff_gen : ∀ k X, φ (k + 1) X - φ k X =
      (γ / 2) * clvrWeight ι κ γ α (k + 1) * ‖X‖ ^ 2 +
      clvrWeight ι κ γ α (k + 1) * ⟪C + zMat (s k).v, X⟫ +
      (2 * clvrWeight ι κ γ α k) * ⟪zMat (s k).v - zMat (s k).vPrev, X⟫ := fun k X ↦ by
    simp only [φ, clvrProxObj_def, clvrCumWeight_succ, clvrWeight_succ]
    rw [show (s (k + 1)).qPrev = (s k).qPrev + clvrStepWeight ι κ γ α k • (C + zMat (s k).v) +
        (2 * clvrWeight ι κ γ α k) • (zMat (s k).v - zMat (s k).vPrev) from rfl,
      matrix_inner_add_left, matrix_inner_add_left, matrix_inner_smul_left,
      matrix_inner_smul_left]; ring
  have hprox_min : ∀ (m : ℕ) {Y : Matrix ι κ ℝ}, (∀ i j, 0 ≤ Y i j) →
      ((α + γ * clvrCumWeight ι κ γ α m) / 2) * ‖Y - (s m).x‖ ^ 2 ≤
        φ m Y - φ m (s m).x := fun m Y hY ↦ by
    cases m with
    | zero => exact clvrProxObj_zero_sub_ge α γ X₀ Y
    | succ m =>
      simpa only [φ, ← show (s (m + 1)).x =
        clvrProxMin α γ (clvrCumWeight ι κ γ α (m + 1)) X₀ (s (m + 1)).qPrev from rfl] using
        clvrProxObj_sub_clvrProxMin_ge hα hγ (clvrCumWeight_nonneg ι κ γ α (m + 1))
          X₀ (s (m + 1)).qPrev hY
  have hstep_low : ∀ k, ((α + γ * clvrCumWeight ι κ γ α k) / 2) * ‖(s (k + 1)).x - (s k).x‖ ^ 2 +
      (γ / 2) * clvrWeight ι κ γ α (k + 1) * ‖(s (k + 1)).x‖ ^ 2 +
      clvrWeight ι κ γ α (k + 1) * ⟪C + zMat (s k).v, (s (k + 1)).x⟫ +
      (2 * clvrWeight ι κ γ α k) * ⟪zMat (s k).v - zMat (s k).vPrev, (s (k + 1)).x⟫ ≤
      φ (k + 1) (s (k + 1)).x - φ k (s k).x := fun k ↦ by
    linarith [hprox_min k (clvrIter_succ_x_nonneg C hγ hα a b X₀ ω k), hdiff_gen k (s (k + 1)).x]
  have hsum_low : ∑ k ∈ Finset.range K,
      (((α + γ * clvrCumWeight ι κ γ α k) / 2) * ‖(s (k + 1)).x - (s k).x‖ ^ 2 +
        (γ / 2) * clvrWeight ι κ γ α (k + 1) * ‖(s (k + 1)).x‖ ^ 2 +
        clvrWeight ι κ γ α (k + 1) * ⟪C + zMat (s k).v, (s (k + 1)).x⟫ +
        (2 * clvrWeight ι κ γ α k) * ⟪zMat (s k).v - zMat (s k).vPrev, (s (k + 1)).x⟫) ≤
      φ K (s K).x := by
    have hφ0 : φ 0 (s 0).x = 0 := by change clvrProxObj α γ 0 X₀ 0 X₀ = 0; simp [clvrProxObj_def]
    exact (Finset.sum_le_sum fun k _ ↦ hstep_low k).trans_eq
      (by rw [Finset.sum_range_sub (fun k ↦ φ k (s k).x) K, hφ0, sub_zero])
  have hlast := hprox_min K hXnn
  have hsum_upp : φ K XStar = (α / 2) * ‖XStar - X₀‖ ^ 2 +
      ∑ k ∈ Finset.range K,
        ((γ / 2) * clvrWeight ι κ γ α (k + 1) * ‖XStar‖ ^ 2 +
          clvrWeight ι κ γ α (k + 1) * ⟪C + zMat (s k).v, XStar⟫ +
          (2 * clvrWeight ι κ γ α k) * ⟪zMat (s k).v - zMat (s k).vPrev, XStar⟫) := by
    have hφ0 : φ 0 XStar = (α / 2) * ‖XStar - X₀‖ ^ 2 := by
      change clvrProxObj α γ 0 X₀ 0 XStar = _; simp [clvrProxObj_def]
    rw [← Finset.sum_congr rfl fun k _ ↦ hdiff_gen k XStar,
      Finset.sum_range_sub (fun k ↦ φ k XStar) K, hφ0]; ring
  have hterm : ∀ k, clvrWeight ι κ γ α (k + 1) * (regObj C γ (s (k + 1)).x - regObj C γ XStar) +
      ((α + γ * clvrCumWeight ι κ γ α k) / 2) * ‖(s (k + 1)).x - (s k).x‖ ^ 2 +
      clvrWeight ι κ γ α (k + 1) * ⟪(s k).v, r (k + 1)⟫ +
      (2 * clvrWeight ι κ γ α k) * ⟪(s k).v - (s k).vPrev, r (k + 1)⟫ =
      (((α + γ * clvrCumWeight ι κ γ α k) / 2) * ‖(s (k + 1)).x - (s k).x‖ ^ 2 +
        (γ / 2) * clvrWeight ι κ γ α (k + 1) * ‖(s (k + 1)).x‖ ^ 2 +
        clvrWeight ι κ γ α (k + 1) * ⟪C + zMat (s k).v, (s (k + 1)).x⟫ +
        (2 * clvrWeight ι κ γ α k) * ⟪zMat (s k).v - zMat (s k).vPrev, (s (k + 1)).x⟫) -
      ((γ / 2) * clvrWeight ι κ γ α (k + 1) * ‖XStar‖ ^ 2 +
        clvrWeight ι κ γ α (k + 1) * ⟪C + zMat (s k).v, XStar⟫ +
        (2 * clvrWeight ι κ γ α k) * ⟪zMat (s k).v - zMat (s k).vPrev, XStar⟫) := fun k ↦ by
    rw [regObj_eq_inner_add_norm_sq, regObj_eq_inner_add_norm_sq, matrix_inner_add_left,
      matrix_inner_add_left, ← zMat_sub, inner_zMat_eq, inner_zMat_eq, inner_zMat_eq,
      inner_zMat_eq, show r (k + 1) = margOp (s (k + 1)).x - margOp XStar by simp [r, hXmarg],
      inner_sub_right, inner_sub_right]; ring
  have hcomb : ∑ k ∈ Finset.range K,
      (clvrWeight ι κ γ α (k + 1) * (regObj C γ (s (k + 1)).x - regObj C γ XStar) +
        ((α + γ * clvrCumWeight ι κ γ α k) / 2) * ‖(s (k + 1)).x - (s k).x‖ ^ 2 +
        clvrWeight ι κ γ α (k + 1) * ⟪(s k).v, r (k + 1)⟫ +
        (2 * clvrWeight ι κ γ α k) * ⟪(s k).v - (s k).vPrev, r (k + 1)⟫) +
      ((α + γ * clvrCumWeight ι κ γ α K) / 2) * ‖XStar - (s K).x‖ ^ 2 ≤
      (α / 2) * ‖XStar - X₀‖ ^ 2 := by
    rw [Finset.sum_congr rfl fun k _ ↦ hterm k, Finset.sum_sub_distrib]; linarith
  simp only [Finset.sum_add_distrib] at hcomb; change _ ≤ _; linarith

/-- Jensen inequality for `regObj C γ` over finite nonnegative weights. -/
private lemma regObj_convex_sum_le (C : Matrix ι κ ℝ) {γ : ℝ} (hγ : 0 ≤ γ)
    {ι' : Type*} (s : Finset ι') (w : ι' → ℝ) (x : ι' → Matrix ι κ ℝ)
    (hw : ∀ k ∈ s, 0 ≤ w k) (hsum : ∑ k ∈ s, w k = 1) :
    regObj C γ (∑ k ∈ s, w k • x k) ≤ ∑ k ∈ s, w k * regObj C γ (x k) := by
  classical
  have hconv : ∀ (X Y : Matrix ι κ ℝ) (u v : ℝ), 0 ≤ u → 0 ≤ v → u + v = 1 →
      regObj C γ (u • X + v • Y) ≤ u * regObj C γ X + v * regObj C γ Y := fun X Y u v hu hv huv ↦ by
    have hsc := (strongConvexOn_regObj C γ).2 (Set.mem_univ X) (Set.mem_univ Y) hu hv huv
    simp only [smul_eq_mul] at hsc; linarith [show 0 ≤ γ / 2 * u * v * ‖X - Y‖ ^ 2 by positivity]
  induction s using Finset.induction_on generalizing w with
  | empty => simp at hsum
  | @insert k t hk ih =>
    rw [Finset.sum_insert hk] at hsum ⊢
    have hw_k : 0 ≤ w k := hw k (Finset.mem_insert_self k t)
    have hw_t : ∀ j ∈ t, 0 ≤ w j := fun j hj ↦ hw j (Finset.mem_insert_of_mem hj)
    set S : ℝ := ∑ j ∈ t, w j
    have hS : 0 ≤ S := Finset.sum_nonneg hw_t
    by_cases hS0 : S = 0
    · have hw_j0 := (Finset.sum_eq_zero_iff_of_nonneg hw_t).1 hS0
      have hw1 : w k = 1 := by linarith
      have hs1 : ∑ j ∈ t, w j • x j = 0 := Finset.sum_eq_zero fun j hj ↦ by simp [hw_j0 j hj]
      have hs2 : ∑ j ∈ t, w j * regObj C γ (x j) = 0 :=
        Finset.sum_eq_zero fun j hj ↦ by simp [hw_j0 j hj]
      rw [Finset.sum_insert hk, hw1, one_smul, one_mul, hs1, hs2, add_zero, add_zero]
    · have hS_pos : 0 < S := lt_of_le_of_ne hS (Ne.symm hS0)
      set Y : Matrix ι κ ℝ := (1 / S) • ∑ j ∈ t, w j • x j
      have hvec : w k • x k + ∑ j ∈ t, w j • x j = w k • x k + S • Y := by
        dsimp only [Y]; rw [smul_smul, mul_one_div, div_self hS_pos.ne', one_smul]
      have hih := ih (fun j ↦ w j / S) (fun j hj ↦ div_nonneg (hw_t j hj) hS_pos.le)
        (by rw [← Finset.sum_div, div_self hS_pos.ne'])
      have hih' : S * regObj C γ Y ≤ ∑ j ∈ t, w j * regObj C γ (x j) := by
        have hm := mul_le_mul_of_nonneg_left hih hS_pos.le
        have hY : Y = ∑ j ∈ t, (w j / S) • x j := by
          dsimp only [Y]; rw [Finset.smul_sum]
          exact Finset.sum_congr rfl fun j _ ↦ by rw [smul_smul, one_div_mul_eq_div]
        rw [← hY, Finset.mul_sum] at hm
        exact hm.trans_eq (Finset.sum_congr rfl fun j _ ↦ by
          rw [← mul_assoc, mul_div_cancel₀ _ hS_pos.ne'])
      rw [hvec, Finset.sum_insert hk]
      exact (hconv (x k) Y (w k) S hw_k hS_pos.le hsum).trans (by linarith)

/-- Sum of `regObj` suboptimality dominates averaged `regObj` suboptimality by convexity. -/
private lemma clvrAvgPlan_regObj_sub_le (C : Matrix ι κ ℝ) {γ α : ℝ} (hγ : 0 ≤ γ) (hα : 0 < α)
    (a : ι → ℝ) (b : κ → ℝ) (X₀ : Matrix ι κ ℝ) {K : ℕ} (hK : 0 < K)
    (hN : 0 < Fintype.card ι + Fintype.card κ) (ω : Fin K → Bool) (XStar : Matrix ι κ ℝ) :
    clvrCumWeight ι κ γ α K *
        (regObj C γ (clvrAvgPlan C γ α a b X₀ K ω) - regObj C γ XStar) ≤
      ∑ k ∈ Finset.range K, clvrWeight ι κ γ α (k + 1) *
        (regObj C γ (clvrIter C γ α a b X₀ (extendBool ω) (k + 1)).x - regObj C γ XStar) := by
  let x := fun k : Fin K ↦ (clvrIter C γ α a b X₀ (extendBool ω) (k.1 + 1)).x
  let w := fun k : Fin K ↦ clvrStepWeight ι κ γ α k.1
  let AK := clvrCumWeight ι κ γ α K
  have hAK_pos : 0 < AK := clvrCumWeight_pos ι κ hγ hα hN hK
  have hw_sum : ∑ k : Fin K, w k = AK := sum_clvrStepWeight_eq_clvrCumWeight ι κ γ α K
  have havg : clvrAvgPlan C γ α a b X₀ K ω = ∑ k : Fin K, (w k / AK) • x k := by
    rw [clvrAvgPlan_def, Finset.smul_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by
      simp only [smul_smul, div_eq_mul_inv, x, w, AK]; congr 1; ring
  have hjensen := regObj_convex_sum_le C hγ Finset.univ (fun k : Fin K ↦ w k / AK) x
    (fun k _ ↦ div_nonneg (clvrStepWeight_nonneg ι κ γ α k.1) hAK_pos.le)
    (by rw [← Finset.sum_div, hw_sum, div_self hAK_pos.ne'])
  have h1 : AK * (regObj C γ (clvrAvgPlan C γ α a b X₀ K ω) - regObj C γ XStar) ≤
      ∑ k : Fin K, w k * (regObj C γ (x k) - regObj C γ XStar) := by
    rw [havg]
    have hmul := mul_le_mul_of_nonneg_left hjensen hAK_pos.le
    simp only [Finset.mul_sum] at hmul
    have hleft : ∑ k : Fin K, AK * ((w k / AK) * regObj C γ (x k)) =
        ∑ k : Fin K, w k * regObj C γ (x k) :=
      Finset.sum_congr rfl fun k _ ↦ by field_simp [hAK_pos.ne']
    have hright : AK * regObj C γ XStar = ∑ k : Fin K, w k * regObj C γ XStar := by
      rw [← Finset.sum_mul, hw_sum]
    simp only [mul_sub, Finset.sum_sub_distrib]; linarith
  refine h1.trans_eq ?_
  rw [← Fin.sum_univ_eq_sum_range (fun k ↦ clvrWeight ι κ γ α (k + 1) *
    (regObj C γ (clvrIter C γ α a b X₀ (extendBool ω) (k + 1)).x - regObj C γ XStar)) K]; rfl

/-- Zero expectation of the martingale-difference sum involving ghost iterates `u_k`. -/
private lemma clvr_martingale_expect_zero (C : Matrix ι κ ℝ) (γ α : ℝ) (a : ι → ℝ) (b : κ → ℝ)
    (X₀ : Matrix ι κ ℝ) (K : ℕ) :
    clvrExpect (K := K) (fun ω ↦ ∑ k : Fin K, clvrWeight ι κ γ α (k.1 + 1) *
      ⟪clvrGhostIter C γ α a b X₀ (extendBool ω) k.1 -
          (clvrIter C γ α a b X₀ (extendBool ω) k.1).v,
        (margOp (clvrIter C γ α a b X₀ (extendBool ω) (k.1 + 1)).x - pairToVec a b) -
          (2 : ℝ) • blockProj (ω k)
            (margOp (clvrIter C γ α a b X₀ (extendBool ω) (k.1 + 1)).x - pairToVec a b)⟫) = 0 := by
  rw [clvrExpect_sum]; refine Finset.sum_eq_zero fun k _ ↦ ?_; rw [clvrExpect_mul_left]
  let g : (Fin K → Bool) → Bool → ℝ := fun ω ξ ↦
    let s := clvrIter C γ α a b X₀ (extendBool ω) k.1
    let r := margOp (clvrNextX C γ α X₀ k.1 s) - pairToVec a b
    ⟪clvrGhostIter C γ α a b X₀ (extendBool ω) k.1 - s.v, r - (2 : ℝ) • blockProj ξ r⟫
  have hg : ∀ ω b0, g (Function.update ω k b0) = g ω := fun ω b0 ↦ by
    dsimp only [g]
    rw [clvrIter_congr C γ α a b X₀ (k := k.1) fun j hj ↦ extendBool_update_eq_of_ne ω k b0 hj.ne,
      clvrGhostIter_congr C γ α a b X₀ (k := k.1)
        fun j hj ↦ extendBool_update_eq_of_ne ω k b0 hj.ne]
  have hsum0 : ∀ ω, g ω true + g ω false = 0 := fun ω ↦ by
    dsimp only [g]
    set r := margOp (clvrNextX C γ α X₀ k.1 (clvrIter C γ α a b X₀ (extendBool ω) k.1)) -
      pairToVec a b
    rw [← inner_add_right]
    have hvec : (r - (2 : ℝ) • blockProj true r) + (r - (2 : ℝ) • blockProj false r) = 0 := by
      calc (r - (2 : ℝ) • blockProj true r) + (r - (2 : ℝ) • blockProj false r)
          = (2 : ℝ) • r - (2 : ℝ) • (blockProj true r + blockProj false r) := by
            rw [smul_add]; module
        _ = 0 := by rw [blockProj_true_add_false r, sub_self]
    rw [hvec, inner_zero_right]
  change clvrWeight ι κ γ α (k.1 + 1) * clvrExpect (fun ω ↦ g ω (ω k)) = 0
  rw [clvrExpect_update_eq k g hg, ← clvrExpect_add]; simp only [hsum0, clvrExpect_const, mul_zero]

/-- Zero expectation of the quadratic variance-cancellation sum across steps `0 ≤ k < K - 1`. -/
private lemma clvr_variance_expect_zero (C : Matrix ι κ ℝ) (γ α : ℝ) (a : ι → ℝ) (b : κ → ℝ)
    (X₀ : Matrix ι κ ℝ) (K' : ℕ) :
    clvrExpect (K := K' + 1) (fun ω ↦ ∑ k : Fin K',
      ((α / 2) * (clvrWeight ι κ γ α (k.1 + 1)) ^ 2) *
        (‖margOp (clvrIter C γ α a b X₀ (extendBool ω) (k.1 + 1)).x - pairToVec a b‖ ^ 2 -
          2 * ‖blockProj (ω ⟨k.1, Nat.lt_succ_of_lt k.2⟩)
            (margOp (clvrIter C γ α a b X₀ (extendBool ω) (k.1 + 1)).x -
              pairToVec a b)‖ ^ 2)) = 0 := by
  rw [clvrExpect_sum]; refine Finset.sum_eq_zero fun k _ ↦ ?_; rw [clvrExpect_mul_left]
  let k0 : Fin (K' + 1) := ⟨k.1, Nat.lt_succ_of_lt k.2⟩
  let g : (Fin (K' + 1) → Bool) → Bool → ℝ := fun ω ξ ↦
    let r := margOp (clvrNextX C γ α X₀ k.1 (clvrIter C γ α a b X₀ (extendBool ω) k.1)) -
      pairToVec a b
    ‖r‖ ^ 2 - 2 * ‖blockProj ξ r‖ ^ 2
  have hg : ∀ ω b0, g (Function.update ω k0 b0) = g ω := fun ω b0 ↦ by
    dsimp only [g]
    rw [clvrIter_congr C γ α a b X₀ (k := k.1) fun j hj ↦ extendBool_update_eq_of_ne ω k0 b0 hj.ne]
  have hsum0 : ∀ ω, g ω true + g ω false = 0 := fun ω ↦ by
    dsimp only [g]
    linarith [norm_sq_blockProj_true_add_false
      (margOp (clvrNextX C γ α X₀ k.1 (clvrIter C γ α a b X₀ (extendBool ω) k.1)) -
        pairToVec a b)]
  change ((α / 2) * (clvrWeight ι κ γ α (k.1 + 1)) ^ 2) * clvrExpect (fun ω ↦ g ω (ω k0)) = 0
  rw [clvrExpect_update_eq k0 g hg, ← clvrExpect_add]; simp only [hsum0, clvrExpect_const, mul_zero]

/-- **Master pathwise inequality** for any `K = K' + 1` and any path-dependent test vector `v`. -/
private lemma clvr_pathwise_gap_bound (C : Matrix ι κ ℝ) {γ α : ℝ} (hγ : 0 ≤ γ) (hα : 0 < α)
    (hN : 0 < Fintype.card ι + Fintype.card κ) (a : ι → ℝ) (b : κ → ℝ) (X₀ : Matrix ι κ ℝ)
    (K' : ℕ) {XStar : Matrix ι κ ℝ} (hXnn : ∀ i j, 0 ≤ XStar i j)
    (hXmarg : margOp XStar = pairToVec a b)
    (ω : Fin (K' + 1) → Bool) (v : EuclideanSpace ℝ (ι ⊕ κ)) :
    clvrCumWeight ι κ γ α (K' + 1) *
        ((regObj C γ (clvrAvgPlan C γ α a b X₀ (K' + 1) ω) - regObj C γ XStar) +
          ⟪v, margOp (clvrAvgPlan C γ α a b X₀ (K' + 1) ω) - pairToVec a b⟫) ≤
      (α / 2) * ‖XStar - X₀‖ ^ 2 + (1 / α) * ‖v‖ ^ 2 +
        (∑ k : Fin (K' + 1), clvrWeight ι κ γ α (k.1 + 1) *
          ⟪clvrGhostIter C γ α a b X₀ (extendBool ω) k.1 -
              (clvrIter C γ α a b X₀ (extendBool ω) k.1).v,
            (margOp (clvrIter C γ α a b X₀ (extendBool ω) (k.1 + 1)).x - pairToVec a b) -
              (2 : ℝ) • blockProj (ω k)
                (margOp (clvrIter C γ α a b X₀ (extendBool ω) (k.1 + 1)).x -
                  pairToVec a b)⟫) +
        (∑ k : Fin K', ((α / 2) * (clvrWeight ι κ γ α (k.1 + 1)) ^ 2) *
          (‖margOp (clvrIter C γ α a b X₀ (extendBool ω) (k.1 + 1)).x - pairToVec a b‖ ^ 2 -
            2 * ‖blockProj (ω ⟨k.1, Nat.lt_succ_of_lt k.2⟩)
              (margOp (clvrIter C γ α a b X₀ (extendBool ω) (k.1 + 1)).x -
                pairToVec a b)‖ ^ 2)) := by
  let ωh := extendBool ω
  let s := clvrIter C γ α a b X₀ ωh
  let u := clvrGhostIter C γ α a b X₀ ωh
  let r := fun k ↦ margOp (s k).x - pairToVec a b
  let wt := clvrWeight ι κ γ α
  let AK := clvrCumWeight ι κ γ α (K' + 1)
  have hAK_pos : 0 < AK := clvrCumWeight_pos ι κ hγ hα hN (Nat.succ_pos K')
  have htel := clvr_primal_telescope C hγ hα a b X₀ ωh (K' + 1) hXnn hXmarg
  change (∑ k ∈ Finset.range (K' + 1), wt (k + 1) * (regObj C γ (s (k + 1)).x - regObj C γ XStar)) +
      (∑ k ∈ Finset.range (K' + 1),
        ((α + γ * clvrCumWeight ι κ γ α k) / 2) * ‖(s (k + 1)).x - (s k).x‖ ^ 2) +
      ((α + γ * AK) / 2) * ‖XStar - (s (K' + 1)).x‖ ^ 2 ≤
      (α / 2) * ‖XStar - X₀‖ ^ 2 -
        (∑ k ∈ Finset.range (K' + 1), wt (k + 1) * ⟪(s k).v, r (k + 1)⟫) -
        ∑ k ∈ Finset.range (K' + 1), (2 * wt k) * ⟪(s k).v - (s k).vPrev, r (k + 1)⟫ at htel
  have havg_obj := clvrAvgPlan_regObj_sub_le C hγ hα a b X₀ (Nat.succ_pos K') hN ω XStar
  change AK * (regObj C γ (clvrAvgPlan C γ α a b X₀ (K' + 1) ω) - regObj C γ XStar) ≤
      ∑ k ∈ Finset.range (K' + 1),
        wt (k + 1) * (regObj C γ (s (k + 1)).x - regObj C γ XStar) at havg_obj
  have havg_marg : AK * ⟪v, margOp (clvrAvgPlan C γ α a b X₀ (K' + 1) ω) - pairToVec a b⟫ =
      ∑ k ∈ Finset.range (K' + 1), wt (k + 1) * ⟪v, r (k + 1)⟫ := by
    have hm1 : AK • (margOp (clvrAvgPlan C γ α a b X₀ (K' + 1) ω) - pairToVec a b) =
        ∑ k ∈ Finset.range (K' + 1), wt (k + 1) • r (k + 1) := by
      rw [clvrAvgPlan_def, map_smul, smul_sub, smul_smul, mul_one_div, div_self hAK_pos.ne',
        one_smul, map_sum, ← Fin.sum_univ_eq_sum_range (fun k ↦ wt (k + 1) • r (k + 1)) (K' + 1)]
      have hw : pairToVec a b = (1 / AK) • ∑ k : Fin (K' + 1), wt (k.1 + 1) • pairToVec a b := by
        rw [← Finset.sum_smul, smul_smul,
          show ∑ k : Fin (K' + 1), wt (k.1 + 1) = AK from
            sum_clvrStepWeight_eq_clvrCumWeight ι κ γ α (K' + 1),
          one_div_mul_cancel hAK_pos.ne', one_smul]
      nth_rw 1 [hw, smul_smul, mul_one_div, div_self hAK_pos.ne', one_smul]
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun k _ ↦ by
        dsimp only [wt]; rw [clvrWeight_succ, map_smul, ← smul_sub]
    rw [← real_inner_smul_right, hm1, inner_sum]
    exact Finset.sum_congr rfl fun k _ ↦ real_inner_smul_right _ _ _
  have hdv : ∀ k, (s (k + 1)).v - (s k).v =
      (2 * α * wt (k + 1)) • blockProj (ωh k) (r (k + 1)) := fun _ ↦ add_sub_cancel_left _ _
  have hpol : ∀ x y : EuclideanSpace ℝ (ι ⊕ κ), (1 / α) * ⟪v - x, y - x⟫ =
      (1 / (2 * α)) * (‖v - x‖ ^ 2 - ‖v - y‖ ^ 2) + (1 / (2 * α)) * ‖y - x‖ ^ 2 := fun x y ↦ by
    have hid : ‖v - y‖ ^ 2 = ‖v - x‖ ^ 2 - 2 * ⟪v - x, y - x⟫ + ‖y - x‖ ^ 2 := by
      simpa only [sub_sub_sub_cancel_right] using norm_sub_sq_real (v - x) (y - x)
    field_simp [hα.ne']; linarith
  have hsplit_v : ∀ k, wt (k + 1) * ⟪v - (s k).v, r (k + 1)⟫ =
      (1 / (2 * α)) * (‖v - (s k).v‖ ^ 2 - ‖v - (s (k + 1)).v‖ ^ 2) +
        (1 / (2 * α)) * ‖(s (k + 1)).v - (s k).v‖ ^ 2 +
      (1 / (2 * α)) * (‖v - u k‖ ^ 2 - ‖v - u (k + 1)‖ ^ 2) +
        (α / 2) * (wt (k + 1)) ^ 2 * ‖r (k + 1)‖ ^ 2 +
      wt (k + 1) * ⟪u k - (s k).v, r (k + 1) - (2 : ℝ) • blockProj (ωh k) (r (k + 1))⟫ := fun k ↦ by
    have hu_sq : (1 / (2 * α)) * ‖u (k + 1) - u k‖ ^ 2 =
        (α / 2) * (wt (k + 1)) ^ 2 * ‖r (k + 1)‖ ^ 2 := by
      have hdu : u (k + 1) - u k = (α * wt (k + 1)) •
          (r (k + 1) - (2 : ℝ) • blockProj (ωh k) (r (k + 1))) := add_sub_cancel_left _ _
      rw [hdu, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
        norm_sq_sub_two_smul_blockProj (ωh k) (r (k + 1))]; field_simp [hα.ne']
    have hin1 : (1 / α) * ⟪v - (s k).v, (s (k + 1)).v - (s k).v⟫ =
        wt (k + 1) * ⟪v - (s k).v, (2 : ℝ) • blockProj (ωh k) (r (k + 1))⟫ := by
      rw [hdv k, real_inner_smul_right, real_inner_smul_right]; field_simp [hα.ne']
    have hin2 : (1 / α) * ⟪v - u k, u (k + 1) - u k⟫ +
        wt (k + 1) * ⟪u k - (s k).v, r (k + 1) - (2 : ℝ) • blockProj (ωh k) (r (k + 1))⟫ =
        wt (k + 1) * ⟪v - (s k).v, r (k + 1) - (2 : ℝ) • blockProj (ωh k) (r (k + 1))⟫ := by
      have hdu : u (k + 1) - u k = (α * wt (k + 1)) •
          (r (k + 1) - (2 : ℝ) • blockProj (ωh k) (r (k + 1))) := add_sub_cancel_left _ _
      rw [hdu, real_inner_smul_right, show v - (s k).v = (v - u k) + (u k - (s k).v) by abel,
        inner_add_left, mul_add]; field_simp [hα.ne']
    have hin_tot : wt (k + 1) * ⟪v - (s k).v, r (k + 1)⟫ =
        (1 / α) * ⟪v - (s k).v, (s (k + 1)).v - (s k).v⟫ + (1 / α) * ⟪v - u k, u (k + 1) - u k⟫ +
        wt (k + 1) * ⟪u k - (s k).v, r (k + 1) - (2 : ℝ) • blockProj (ωh k) (r (k + 1))⟫ := by
      nth_rw 1 [show r (k + 1) = (2 : ℝ) • blockProj (ωh k) (r (k + 1)) +
        (r (k + 1) - (2 : ℝ) • blockProj (ωh k) (r (k + 1))) by abel]
      rw [inner_add_right, mul_add]; linarith
    linarith [hpol (s k).v (s (k + 1)).v, hpol (u k) (u (k + 1))]
  have hv_norm_sq : ∀ k, (2 * wt (k + 1)) * ⟪(s (k + 1)).v - (s k).v, r (k + 1)⟫ =
      (1 / α) * ‖(s (k + 1)).v - (s k).v‖ ^ 2 := fun k ↦ by
    rw [hdv k, real_inner_smul_left, inner_blockProj_self, norm_smul,
      Real.norm_eq_abs, mul_pow, sq_abs]; field_simp [hα.ne']
  have hshift_r : ∑ k ∈ Finset.range (K' + 1), (2 * wt k) * ⟪(s k).v - (s k).vPrev, r (k + 1)⟫ =
      (∑ k ∈ Finset.range (K' + 1),
        (2 * wt k) * ⟪(s k).v - (s k).vPrev, margOp ((s (k + 1)).x - (s k).x)⟫) +
      ∑ k ∈ Finset.range K', (2 * wt (k + 1)) * ⟪(s (k + 1)).v - (s k).v, r (k + 1)⟫ := by
    have hsplit_k : ∀ k, (2 * wt k) * ⟪(s k).v - (s k).vPrev, r (k + 1)⟫ =
        (2 * wt k) * ⟪(s k).v - (s k).vPrev, margOp ((s (k + 1)).x - (s k).x)⟫ +
        (2 * wt k) * ⟪(s k).v - (s k).vPrev, r k⟫ := fun k ↦ by
      nth_rw 1 [show r (k + 1) = margOp ((s (k + 1)).x - (s k).x) + r k by
        simp only [r, map_sub]; abel]
      rw [inner_add_right, mul_add]
    rw [Finset.sum_congr rfl fun k _ ↦ hsplit_k k, Finset.sum_add_distrib]
    congr 1; rw [Finset.sum_range_succ', show (2 * wt 0) * ⟪(s 0).v - (s 0).vPrev, r 0⟫ = 0 by
      simp [wt], add_zero]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [show (s (k + 1)).vPrev = (s k).v from rfl]
  have htel_nn : ∀ z : ℕ → EuclideanSpace ℝ (ι ⊕ κ), z 0 = 0 →
      ∑ k ∈ Finset.range (K' + 1), (1 / (2 * α)) * (‖v - z k‖ ^ 2 - ‖v - z (k + 1)‖ ^ 2) ≤
        (1 / (2 * α)) * ‖v‖ ^ 2 := fun z hz0 ↦ by
    have hneg : ∑ k ∈ Finset.range (K' + 1), (‖v - z (k + 1)‖ ^ 2 - ‖v - z k‖ ^ 2) =
        ‖v - z (K' + 1)‖ ^ 2 - ‖v‖ ^ 2 := by
      rw [Finset.sum_range_sub (fun k ↦ ‖v - z k‖ ^ 2) (K' + 1), hz0, sub_zero]
    have hsum : ∑ k ∈ Finset.range (K' + 1), (‖v - z k‖ ^ 2 - ‖v - z (k + 1)‖ ^ 2) =
        ‖v‖ ^ 2 - ‖v - z (K' + 1)‖ ^ 2 := by
      have h1 : (∑ k ∈ Finset.range (K' + 1), (‖v - z k‖ ^ 2 - ‖v - z (k + 1)‖ ^ 2)) +
          (∑ k ∈ Finset.range (K' + 1), (‖v - z (k + 1)‖ ^ 2 - ‖v - z k‖ ^ 2)) = 0 := by
        rw [← Finset.sum_add_distrib]; simp
      linarith
    rw [← Finset.mul_sum, hsum, mul_sub]
    linarith [show 0 ≤ (1 / (2 * α)) * ‖v - z (K' + 1)‖ ^ 2 by positivity]
  have hsum_v := htel_nn (fun k ↦ (s k).v) rfl; have hsum_u := htel_nn u rfl
  have hcross_le : -∑ k ∈ Finset.range (K' + 1),
      (2 * wt k) * ⟪(s k).v - (s k).vPrev, margOp ((s (k + 1)).x - (s k).x)⟫ ≤
      (∑ k ∈ Finset.range K', (1 / (4 * α)) * ‖(s (k + 1)).v - (s k).v‖ ^ 2) +
      ∑ k ∈ Finset.range (K' + 1),
        ((α + γ * clvrCumWeight ι κ γ α k) / 2) * ‖(s (k + 1)).x - (s k).x‖ ^ 2 := by
    rw [Finset.sum_range_succ', show (2 * wt 0) * ⟪(s 0).v - (s 0).vPrev,
      margOp ((s 1).x - (s 0).x)⟫ = 0 by simp [wt], add_zero, Finset.sum_range_succ']
    have h0nn : 0 ≤ ((α + γ * clvrCumWeight ι κ γ α 0) / 2) * ‖(s 1).x - (s 0).x‖ ^ 2 :=
      mul_nonneg (div_nonneg (add_nonneg hα.le (mul_nonneg hγ (clvrCumWeight_nonneg ι κ γ α 0)))
        zero_le_two) (sq_nonneg _)
    have hpt : ∀ k ∈ Finset.range K',
        -(2 * wt (k + 1)) * ⟪(s (k + 1)).v - (s (k + 1)).vPrev,
            margOp ((s (k + 1 + 1)).x - (s (k + 1)).x)⟫ ≤
          (1 / (4 * α)) * ‖(s (k + 1)).v - (s k).v‖ ^ 2 +
            ((α + γ * clvrCumWeight ι κ γ α (k + 1)) / 2) *
              ‖(s (k + 1 + 1)).x - (s (k + 1)).x‖ ^ 2 := by
      intro k _; rw [show (s (k + 1)).vPrev = (s k).v from rfl]
      set dv := (s (k + 1)).v - (s k).v; set dx := (s (k + 1 + 1)).x - (s (k + 1)).x
      have hcs : -((2 * wt (k + 1)) * ⟪dv, margOp dx⟫) ≤ 2 * wt (k + 1) * ‖dv‖ * ‖margOp dx‖ := by
        have h1 : -⟪dv, margOp dx⟫ ≤ ‖dv‖ * ‖margOp dx‖ :=
          (neg_le_abs _).trans (abs_real_inner_le_norm _ _)
        nlinarith [clvrWeight_nonneg ι κ γ α (k + 1)]
      have hyoung : 2 * wt (k + 1) * ‖dv‖ * ‖margOp dx‖ ≤
          (1 / (4 * α)) * ‖dv‖ ^ 2 + 4 * α * (wt (k + 1)) ^ 2 * ‖margOp dx‖ ^ 2 := by
        have hsq : 0 ≤
            (‖dv‖ / (2 * Real.sqrt α) - 2 * Real.sqrt α * wt (k + 1) * ‖margOp dx‖) ^ 2 :=
          sq_nonneg _
        have hex : (‖dv‖ / (2 * Real.sqrt α) - 2 * Real.sqrt α * wt (k + 1) * ‖margOp dx‖) ^ 2 =
            (1 / (4 * α)) * ‖dv‖ ^ 2 - 2 * wt (k + 1) * ‖dv‖ * ‖margOp dx‖ +
              4 * α * (wt (k + 1)) ^ 2 * ‖margOp dx‖ ^ 2 := by
          field_simp [(Real.sqrt_pos.2 hα).ne']
          rw [show (Real.sqrt α) ^ 2 = α from Real.sq_sqrt hα.le]; ring
        linarith
      have hmop : 4 * α * (wt (k + 1)) ^ 2 * ‖margOp dx‖ ^ 2 ≤
          ((α + γ * clvrCumWeight ι κ γ α (k + 1)) / 2) * ‖dx‖ ^ 2 := by
        have hn1 : ‖margOp dx‖ ^ 2 ≤ ((Fintype.card ι + Fintype.card κ : ℕ) : ℝ) * ‖dx‖ ^ 2 := by
          have hsq := pow_le_pow_left₀ (norm_nonneg _) (norm_margOp_le dx) 2
          rwa [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)] at hsq
        have h4 : 4 * α * ((Fintype.card ι + Fintype.card κ : ℕ) : ℝ) * (wt (k + 1)) ^ 2 ≤
            (α + γ * clvrCumWeight ι κ γ α (k + 1)) / 2 :=
          four_mul_alpha_mul_clvrWeight_sq_le ι κ hγ hα (k + 1)
        exact (mul_le_mul_of_nonneg_left hn1 (by positivity)).trans
          ((by ring : 4 * α * (wt (k + 1)) ^ 2 * (((Fintype.card ι + Fintype.card κ : ℕ) : ℝ) *
            ‖dx‖ ^ 2) =
            (4 * α * ((Fintype.card ι + Fintype.card κ : ℕ) : ℝ) * (wt (k + 1)) ^ 2) *
              ‖dx‖ ^ 2).le.trans
            (mul_le_mul_of_nonneg_right h4 (sq_nonneg _)))
      linarith
    have hsum := Finset.sum_le_sum hpt
    simp only [Finset.sum_add_distrib, ← Finset.sum_neg_distrib, Nat.zero_add, neg_mul]
      at hsum h0nn ⊢
    linarith
  have hlast_le : (1 / (2 * α)) * ‖(s (K' + 1)).v - (s K').v‖ ^ 2 +
      (α / 2) * (wt (K' + 1)) ^ 2 * ‖r (K' + 1)‖ ^ 2 ≤
      ((α + γ * AK) / 2) * ‖XStar - (s (K' + 1)).x‖ ^ 2 := by
    have hvlast : (1 / (2 * α)) * ‖(s (K' + 1)).v - (s K').v‖ ^ 2 ≤
        2 * α * (wt (K' + 1)) ^ 2 * ‖r (K' + 1)‖ ^ 2 := by
      rw [hdv K', norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
        show (1 / (2 * α)) * ((2 * α * wt (K' + 1)) ^ 2 * ‖blockProj (ωh K') (r (K' + 1))‖ ^ 2) =
          2 * α * (wt (K' + 1)) ^ 2 * ‖blockProj (ωh K') (r (K' + 1))‖ ^ 2 by field_simp [hα.ne']]
      exact mul_le_mul_of_nonneg_left (norm_sq_blockProj_le (ωh K') (r (K' + 1))) (by positivity)
    have hmr : ‖r (K' + 1)‖ ^ 2 ≤
        ((Fintype.card ι + Fintype.card κ : ℕ) : ℝ) * ‖XStar - (s (K' + 1)).x‖ ^ 2 := by
      rw [show r (K' + 1) = margOp ((s (K' + 1)).x - XStar) by simp [r, hXmarg, map_sub]]
      have hsq := pow_le_pow_left₀ (norm_nonneg _) (norm_margOp_le ((s (K' + 1)).x - XStar)) 2
      rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _), norm_sub_rev] at hsq; exact hsq
    have h4 : 4 * α * ((Fintype.card ι + Fintype.card κ : ℕ) : ℝ) * (wt (K' + 1)) ^ 2 ≤
        (α + γ * clvrCumWeight ι κ γ α (K' + 1)) / 2 :=
      four_mul_alpha_mul_clvrWeight_sq_le ι κ hγ hα (K' + 1)
    have hprod : 4 * α * (wt (K' + 1)) ^ 2 * ‖r (K' + 1)‖ ^ 2 ≤
        ((α + γ * clvrCumWeight ι κ γ α (K' + 1)) / 2) * ‖XStar - (s (K' + 1)).x‖ ^ 2 :=
      (mul_le_mul_of_nonneg_left hmr (by positivity)).trans
        ((by ring : 4 * α * (wt (K' + 1)) ^ 2 * (((Fintype.card ι + Fintype.card κ : ℕ) : ℝ) *
          ‖XStar - (s (K' + 1)).x‖ ^ 2) =
          (4 * α * ((Fintype.card ι + Fintype.card κ : ℕ) : ℝ) * (wt (K' + 1)) ^ 2) *
            ‖XStar - (s (K' + 1)).x‖ ^ 2).le.trans
          (mul_le_mul_of_nonneg_right h4 (sq_nonneg _)))
    have h25 : 2 * α * (wt (K' + 1)) ^ 2 * ‖r (K' + 1)‖ ^ 2 +
        (α / 2) * (wt (K' + 1)) ^ 2 * ‖r (K' + 1)‖ ^ 2 ≤
        4 * α * (wt (K' + 1)) ^ 2 * ‖r (K' + 1)‖ ^ 2 := by
      have hcoef : (2 * α + α / 2) * ((wt (K' + 1)) ^ 2 * ‖r (K' + 1)‖ ^ 2) ≤
          (4 * α) * ((wt (K' + 1)) ^ 2 * ‖r (K' + 1)‖ ^ 2) :=
        mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg (sq_nonneg _) (sq_nonneg _))
      linarith
    dsimp only [AK]; linarith
  have hvar_split : (∑ k ∈ Finset.range (K' + 1), (1 / (2 * α)) * ‖(s (k + 1)).v - (s k).v‖ ^ 2) +
      (∑ k ∈ Finset.range (K' + 1), (α / 2) * (wt (k + 1)) ^ 2 * ‖r (k + 1)‖ ^ 2) -
      (∑ k ∈ Finset.range K', (2 * wt (k + 1)) * ⟪(s (k + 1)).v - (s k).v, r (k + 1)⟫) +
      (∑ k ∈ Finset.range K', (1 / (4 * α)) * ‖(s (k + 1)).v - (s k).v‖ ^ 2) =
      ((1 / (2 * α)) * ‖(s (K' + 1)).v - (s K').v‖ ^ 2 +
        (α / 2) * (wt (K' + 1)) ^ 2 * ‖r (K' + 1)‖ ^ 2) +
      ∑ k ∈ Finset.range K', ((α / 2) * (wt (k + 1)) ^ 2) *
        (‖r (k + 1)‖ ^ 2 - 2 * ‖blockProj (ωh k) (r (k + 1))‖ ^ 2) := by
    rw [Finset.sum_range_succ (fun k ↦ (1 / (2 * α)) * ‖(s (k + 1)).v - (s k).v‖ ^ 2) K',
      Finset.sum_range_succ (fun k ↦ (α / 2) * (wt (k + 1)) ^ 2 * ‖r (k + 1)‖ ^ 2) K',
      Finset.sum_congr rfl fun k _ ↦ hv_norm_sq k]
    have hsub_term : ∀ k, (1 / (2 * α)) * ‖(s (k + 1)).v - (s k).v‖ ^ 2 +
          (α / 2) * (wt (k + 1)) ^ 2 * ‖r (k + 1)‖ ^ 2 -
          (1 / α) * ‖(s (k + 1)).v - (s k).v‖ ^ 2 + (1 / (4 * α)) * ‖(s (k + 1)).v - (s k).v‖ ^ 2 =
        ((α / 2) * (wt (k + 1)) ^ 2) *
          (‖r (k + 1)‖ ^ 2 - 2 * ‖blockProj (ωh k) (r (k + 1))‖ ^ 2) := fun k ↦ by
      have hv2 : ‖(s (k + 1)).v - (s k).v‖ ^ 2 =
          4 * α ^ 2 * (wt (k + 1)) ^ 2 * ‖blockProj (ωh k) (r (k + 1))‖ ^ 2 := by
        rw [hdv k, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]; ring
      rw [hv2]; field_simp [hα.ne']; ring
    have hsum_eq : (∑ x ∈ Finset.range K', (1 / (2 * α)) * ‖(s (x + 1)).v - (s x).v‖ ^ 2) +
        (∑ x ∈ Finset.range K', (α / 2) * (wt (x + 1)) ^ 2 * ‖r (x + 1)‖ ^ 2) -
        (∑ k ∈ Finset.range K', (1 / α) * ‖(s (k + 1)).v - (s k).v‖ ^ 2) +
        (∑ k ∈ Finset.range K', (1 / (4 * α)) * ‖(s (k + 1)).v - (s k).v‖ ^ 2) =
        ∑ k ∈ Finset.range K', ((α / 2) * (wt (k + 1)) ^ 2) *
          (‖r (k + 1)‖ ^ 2 - 2 * ‖blockProj (ωh k) (r (k + 1))‖ ^ 2) := by
      simp only [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun k _ ↦ hsub_term k
    linarith
  have hsplit_sum : ∑ k ∈ Finset.range (K' + 1), wt (k + 1) * ⟪v - (s k).v, r (k + 1)⟫ =
      (∑ k ∈ Finset.range (K' + 1), (1 / (2 * α)) * (‖v - (s k).v‖ ^ 2 - ‖v - (s (k + 1)).v‖ ^ 2)) +
      (∑ k ∈ Finset.range (K' + 1), (1 / (2 * α)) * ‖(s (k + 1)).v - (s k).v‖ ^ 2) +
      (∑ k ∈ Finset.range (K' + 1), (1 / (2 * α)) * (‖v - u k‖ ^ 2 - ‖v - u (k + 1)‖ ^ 2)) +
      (∑ k ∈ Finset.range (K' + 1), (α / 2) * (wt (k + 1)) ^ 2 * ‖r (k + 1)‖ ^ 2) +
      (∑ k ∈ Finset.range (K' + 1),
        wt (k + 1) * ⟪u k - (s k).v, r (k + 1) - (2 : ℝ) • blockProj (ωh k) (r (k + 1))⟫) := by
    rw [Finset.sum_congr rfl fun k _ ↦ hsplit_v k]; simp only [Finset.sum_add_distrib]
  have hdv_split : (∑ k ∈ Finset.range (K' + 1), wt (k + 1) * ⟪v, r (k + 1)⟫) -
      (∑ k ∈ Finset.range (K' + 1), wt (k + 1) * ⟪(s k).v, r (k + 1)⟫) =
      ∑ k ∈ Finset.range (K' + 1), wt (k + 1) * ⟪v - (s k).v, r (k + 1)⟫ := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [inner_sub_left, mul_sub]
  have hω1 : ∑ k : Fin (K' + 1), wt (k.1 + 1) *
      ⟪u k.1 - (s k.1).v, r (k.1 + 1) - (2 : ℝ) • blockProj (ω k) (r (k.1 + 1))⟫ =
      ∑ k ∈ Finset.range (K' + 1), wt (k + 1) *
        ⟪u k - (s k).v, r (k + 1) - (2 : ℝ) • blockProj (ωh k) (r (k + 1))⟫ := by
    rw [← Fin.sum_univ_eq_sum_range (fun k ↦ wt (k + 1) *
      ⟪u k - (s k).v, r (k + 1) - (2 : ℝ) • blockProj (ωh k) (r (k + 1))⟫) (K' + 1)]
    exact Finset.sum_congr rfl fun k _ ↦ by
      congr 4; exact congrArg (fun b ↦ blockProj b _) (extendBool_apply_lt ω k.2).symm
  have hω2 : ∑ k : Fin K', ((α / 2) * (wt (k.1 + 1)) ^ 2) *
      (‖r (k.1 + 1)‖ ^ 2 - 2 * ‖blockProj (ω ⟨k.1, Nat.lt_succ_of_lt k.2⟩) (r (k.1 + 1))‖ ^ 2) =
      ∑ k ∈ Finset.range K', ((α / 2) * (wt (k + 1)) ^ 2) *
        (‖r (k + 1)‖ ^ 2 - 2 * ‖blockProj (ωh k) (r (k + 1))‖ ^ 2) := by
    rw [← Fin.sum_univ_eq_sum_range (fun k ↦ ((α / 2) * (wt (k + 1)) ^ 2) *
      (‖r (k + 1)‖ ^ 2 - 2 * ‖blockProj (ωh k) (r (k + 1))‖ ^ 2)) K']
    exact Finset.sum_congr rfl fun k _ ↦ by
      congr 5; exact congrArg (fun b ↦ blockProj b _)
        (extendBool_apply_lt ω (Nat.lt_succ_of_lt k.2)).symm
  have hv_tot : (1 / (2 * α)) * ‖v‖ ^ 2 + (1 / (2 * α)) * ‖v‖ ^ 2 = (1 / α) * ‖v‖ ^ 2 := by
    field_simp [hα.ne']; ring
  change AK * ((regObj C γ (clvrAvgPlan C γ α a b X₀ (K' + 1) ω) - regObj C γ XStar) +
      ⟪v, margOp (clvrAvgPlan C γ α a b X₀ (K' + 1) ω) - pairToVec a b⟫) ≤ _
  rw [mul_add, havg_marg, hω1, hω2]; linarith

private abbrev clvrMartSum (C : Matrix ι κ ℝ) (γ α : ℝ) (a : ι → ℝ) (b : κ → ℝ)
    (X₀ : Matrix ι κ ℝ) (K' : ℕ) (ω : Fin (K' + 1) → Bool) : ℝ :=
  (∑ k : Fin (K' + 1), clvrWeight ι κ γ α (k.1 + 1) *
    ⟪clvrGhostIter C γ α a b X₀ (extendBool ω) k.1 -
        (clvrIter C γ α a b X₀ (extendBool ω) k.1).v,
      (margOp (clvrIter C γ α a b X₀ (extendBool ω) (k.1 + 1)).x - pairToVec a b) -
        (2 : ℝ) • blockProj (ω k)
          (margOp (clvrIter C γ α a b X₀ (extendBool ω) (k.1 + 1)).x -
            pairToVec a b)⟫) +
  (∑ k : Fin K', ((α / 2) * (clvrWeight ι κ γ α (k.1 + 1)) ^ 2) *
    (‖margOp (clvrIter C γ α a b X₀ (extendBool ω) (k.1 + 1)).x - pairToVec a b‖ ^ 2 -
      2 * ‖blockProj (ω ⟨k.1, Nat.lt_succ_of_lt k.2⟩)
        (margOp (clvrIter C γ α a b X₀ (extendBool ω) (k.1 + 1)).x -
          pairToVec a b)‖ ^ 2))

/-- General finite-`K` convergence theorem for repaired Algorithm 6 (arbitrary `α > 0`, initial
matrix `X₀`, and dual radius `R₂`), proved directly via the ghost-iterate martingale argument. -/
theorem clvr_convergence_general (C : Matrix ι κ ℝ) {γ α : ℝ} (hγ : 0 < γ) (hα : 0 < α)
    {a : ι → ℝ} {b : κ → ℝ} (ha : isSimplexVec a) (hb : isSimplexVec b)
    (X₀ : Matrix ι κ ℝ) {K : ℕ} (hK : 0 < K)
    {lamStar : ι → ℝ} {muStar : κ → ℝ} {R₂ : ℝ}
    (_hopt : primalFromDual C γ lamStar muStar = regOptPlan C γ a b)
    (hdual : dualObj C γ a b lamStar muStar = regObj C γ (regOptPlan C γ a b))
    (hR₂ : ‖pairToVec lamStar muStar‖ ≤ R₂) :
    let XStar := regOptPlan C γ a b
    let N : ℝ := ((Fintype.card ι + Fintype.card κ : ℕ) : ℝ)
    clvrExpect (fun ω ↦
        regObj C γ (clvrAvgPlan C γ α a b X₀ K ω) - regObj C γ XStar) ≤
        (α * ‖XStar - X₀‖ ^ 2) / (2 * clvrCumWeight ι κ γ α K) ∧
      clvrExpect (fun ω ↦
        ‖margOp (clvrAvgPlan C γ α a b X₀ K ω) - pairToVec a b‖) ≤
        (‖XStar - X₀‖ ^ 2 / 2 + (1 + R₂ / α) ^ 2) / clvrCumWeight ι κ γ α K ∧
      (γ ≤ 64 * α * Real.sqrt N →
        clvrExpect (fun ω ↦
          regObj C γ (clvrAvgPlan C γ α a b X₀ K ω) - regObj C γ XStar) ≤
          128 * N * α ^ 2 * ‖XStar - X₀‖ ^ 2 / (γ * (K : ℝ) ^ 2) ∧
        clvrExpect (fun ω ↦
          ‖margOp (clvrAvgPlan C γ α a b X₀ K ω) - pairToVec a b‖) ≤
          256 * N * (α * ‖XStar - X₀‖ ^ 2 / 2 + 2 * (α ^ 2 + R₂ ^ 2) / α) /
            (γ * (K : ℝ) ^ 2)) := by
  intro XStar N
  have : Nonempty ι := ha.nonempty; have : Nonempty κ := hb.nonempty
  have hNpos_nat : 0 < Fintype.card ι + Fintype.card κ := Nat.add_pos_left Fintype.card_pos _
  have hNpos : 0 < N := Nat.cast_pos.2 hNpos_nat
  have hAK_pos : 0 < clvrCumWeight ι κ γ α K := clvrCumWeight_pos ι κ hγ.le hα hNpos_nat hK
  obtain ⟨K', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hK.ne'
  have hXmem : XStar ∈ Matrix.transportPolytope a b := regOptPlan_mem_transportPolytope C hγ ha hb
  have hXnn : ∀ i j, 0 ≤ XStar i j := (Matrix.mem_transportPolytope.1 hXmem).1
  have hXmarg : margOp XStar = pairToVec a b := by
    have hm := (Matrix.hasMarginals_def XStar a b).1 (Matrix.mem_transportPolytope.1 hXmem).2
    rw [margOp_eq_pairToVec]; exact pairToVec_ext hm.1 hm.2
  have hmart_var : clvrExpect (clvrMartSum C γ α a b X₀ K') = 0 := by
    rw [clvrExpect_add, clvr_martingale_expect_zero, clvr_variance_expect_zero, add_zero]
  have hobj_bd : clvrExpect (fun ω ↦
      regObj C γ (clvrAvgPlan C γ α a b X₀ (K' + 1) ω) - regObj C γ XStar) ≤
      (α * ‖XStar - X₀‖ ^ 2) / (2 * clvrCumWeight ι κ γ α (K' + 1)) := by
    have hp0 : ∀ ω : Fin (K' + 1) → Bool,
        clvrCumWeight ι κ γ α (K' + 1) *
          (regObj C γ (clvrAvgPlan C γ α a b X₀ (K' + 1) ω) - regObj C γ XStar) ≤
        (α / 2) * ‖XStar - X₀‖ ^ 2 + clvrMartSum C γ α a b X₀ K' ω := fun ω ↦ by
      rw [← add_assoc]
      simpa only [inner_zero_left, add_zero, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
        not_false_eq_true, zero_pow, mul_zero] using
        clvr_pathwise_gap_bound C hγ.le hα hNpos_nat a b X₀ K' hXnn hXmarg ω 0
    have hex := clvrExpect_mono hp0
    rw [clvrExpect_mul_left, clvrExpect_add, clvrExpect_const, hmart_var, add_zero] at hex
    rw [le_div_iff₀ (by positivity)]; linarith
  let vStar : EuclideanSpace ℝ (ι ⊕ κ) := pairToVec lamStar muStar
  have hlag_ge : ∀ Y : Matrix ι κ ℝ, (∀ i j, 0 ≤ Y i j) →
      0 ≤ regObj C γ Y - regObj C γ XStar + ⟪vStar, margOp Y - pairToVec a b⟫ := fun Y hY ↦ by
    have h1 := dualObj_add_half_mul_norm_sq_le_lagrangian C hγ a b hY lamStar muStar
    have hnn : 0 ≤ (γ / 2) * ∑ i, ∑ j, (Y i j - primalFromDual C γ lamStar muStar i j) ^ 2 :=
      mul_nonneg (half_pos hγ).le
        (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    have hlag : lagrangian C γ a b Y lamStar muStar =
        regObj C γ Y + ⟪vStar, margOp Y - pairToVec a b⟫ := by
      rw [lagrangian_def, inner_vec_eq]
      simp only [vStar, vecLam_eq_apply, vecMu_eq_apply, PiLp.sub_apply,
        margOp_apply_inl, margOp_apply_inr, pairToVec_apply_inl, pairToVec_apply_inr]
      ring
    linarith [h1, hdual, hlag]
  have hres_bd : clvrExpect (fun ω ↦
      ‖margOp (clvrAvgPlan C γ α a b X₀ (K' + 1) ω) - pairToVec a b‖) ≤
      (‖XStar - X₀‖ ^ 2 / 2 + (1 + R₂ / α) ^ 2) / clvrCumWeight ι κ γ α (K' + 1) := by
    let vTest : (Fin (K' + 1) → Bool) → EuclideanSpace ℝ (ι ⊕ κ) := fun ω ↦
      let d := margOp (clvrAvgPlan C γ α a b X₀ (K' + 1) ω) - pairToVec a b
      vStar + if d = 0 then 0 else (α / ‖d‖) • d
    have hp : ∀ ω : Fin (K' + 1) → Bool,
        clvrCumWeight ι κ γ α (K' + 1) * α *
          ‖margOp (clvrAvgPlan C γ α a b X₀ (K' + 1) ω) - pairToVec a b‖ ≤
        (α / 2) * ‖XStar - X₀‖ ^ 2 + (1 / α) * (R₂ + α) ^ 2 +
          clvrMartSum C γ α a b X₀ K' ω := fun ω ↦ by
      set Y := clvrAvgPlan C γ α a b X₀ (K' + 1) ω; set d := margOp Y - pairToVec a b
      have hpath := clvr_pathwise_gap_bound C hγ.le hα hNpos_nat a b X₀ K' hXnn hXmarg ω (vTest ω)
      have hmin : α * ‖d‖ ≤ (regObj C γ Y - regObj C γ XStar) + ⟪vTest ω, d⟫ := by
        have hlg := hlag_ge Y (clvrAvgPlan_nonneg C hγ.le hα a b X₀ (K' + 1) ω)
        have hdir : ⟪vTest ω, d⟫ = ⟪vStar, d⟫ + α * ‖d‖ := by
          dsimp only [vTest]; rw [inner_add_left]; congr 1
          split_ifs with hd0
          · have hd0' : d = 0 := hd0; simp [hd0']
          · change ⟪(α / ‖d‖) • d, d⟫ = α * ‖d‖
            rw [real_inner_smul_left, real_inner_self_eq_norm_sq, sq]
            field_simp [norm_ne_zero_iff.2 hd0]
        linarith
      have hvn : ‖vTest ω‖ ≤ R₂ + α := by
        dsimp only [vTest]
        have h2 : ‖if d = 0 then (0 : EuclideanSpace ℝ (ι ⊕ κ)) else (α / ‖d‖) • d‖ ≤ α := by
          split_ifs with hd0
          · simp [hα.le]
          · rw [norm_smul, Real.norm_of_nonneg (div_nonneg hα.le (norm_nonneg d)),
              div_mul_cancel₀ _ (norm_ne_zero_iff.2 hd0)]
        exact (norm_add_le _ _).trans (add_le_add hR₂ h2)
      have hvsq : (1 / α) * ‖vTest ω‖ ^ 2 ≤ (1 / α) * (R₂ + α) ^ 2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hvn 2) (by positivity)
      have h1 := mul_le_mul_of_nonneg_left hmin hAK_pos.le
      change clvrCumWeight ι κ γ α (K' + 1) * (α * ‖d‖) ≤
        clvrCumWeight ι κ γ α (K' + 1) * (regObj C γ Y - regObj C γ XStar + ⟪vTest ω, d⟫) at h1
      linarith
    have hex := clvrExpect_mono hp
    rw [clvrExpect_mul_left, clvrExpect_add, clvrExpect_const, hmart_var, add_zero] at hex
    rw [le_div_iff₀ hAK_pos]
    have hdiv := (div_le_div_iff_of_pos_right hα).2 hex
    have hrhs : ((α / 2) * ‖XStar - X₀‖ ^ 2 + (1 / α) * (R₂ + α) ^ 2) / α =
        ‖XStar - X₀‖ ^ 2 / 2 + (1 + R₂ / α) ^ 2 := by field_simp [hα.ne']; ring
    have hlhs : clvrCumWeight ι κ γ α (K' + 1) * α *
        clvrExpect (fun ω ↦ ‖margOp (clvrAvgPlan C γ α a b X₀ (K' + 1) ω) - pairToVec a b‖) / α =
        clvrExpect (fun ω ↦ ‖margOp (clvrAvgPlan C γ α a b X₀ (K' + 1) ω) - pairToVec a b‖) *
          clvrCumWeight ι κ γ α (K' + 1) := by field_simp [hα.ne']
    linarith
  refine ⟨hobj_bd, hres_bd, fun hstep ↦ ?_⟩
  have hAK_quad := clvrCumWeight_ge_quadratic ι κ hγ hα hNpos_nat hstep (K' + 1)
  set c := γ / (256 * α * N) * ((K' + 1 : ℕ) : ℝ) ^ 2
  have hc_pos : 0 < c := by positivity
  refine ⟨?_, ?_⟩
  · have h1 : (α * ‖XStar - X₀‖ ^ 2) / (2 * clvrCumWeight ι κ γ α (K' + 1)) ≤
        (α * ‖XStar - X₀‖ ^ 2) / (2 * c) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
    exact hobj_bd.trans (h1.trans_eq (by
      dsimp [c]; field_simp [hγ.ne', hα.ne', hNpos.ne']; ring))
  · have hR_sq : (1 + R₂ / α) ^ 2 ≤ 2 * (α ^ 2 + R₂ ^ 2) / α ^ 2 := by
      have h1 : (1 + R₂ / α) ^ 2 ≤ 2 * (1 + (R₂ / α) ^ 2) := by nlinarith [sq_nonneg (1 - R₂ / α)]
      exact h1.trans_eq (by field_simp [hα.ne'])
    have h1 : (‖XStar - X₀‖ ^ 2 / 2 + (1 + R₂ / α) ^ 2) / clvrCumWeight ι κ γ α (K' + 1) ≤
        (‖XStar - X₀‖ ^ 2 / 2 + 2 * (α ^ 2 + R₂ ^ 2) / α ^ 2) / c :=
      div_le_div₀ (by positivity) (by linarith) hc_pos hAK_quad
    exact hres_bd.trans (h1.trans_eq (by dsimp [c]; field_simp [hγ.ne', hα.ne', hNpos.ne']))

/-- **Theorem 3.7 (`main.tex:515-519`, Song et al. 2022 Corollary 1 for `b = 2`)**: for
`α = √(n + m) (‖C‖_∞ + γ)` and uniform initialization `X_0 = clvrInitPlan`, repaired Algorithm 6
achieves `O((n + m)^2 R^2 / (γ K^2))` regularised objective suboptimality and
`O((n + m)^{3/2} R / (γ K^2))` marginal residual. -/
theorem clvr_convergence {C : Matrix ι κ ℝ} (hC : ∀ i j, 0 ≤ C i j)
    {γ : ℝ} (hγ : 0 < γ) {a : ι → ℝ} {b : κ → ℝ} (ha : isSimplexVec a) (hb : isSimplexVec b)
    {K : ℕ} (hK : 0 < K) :
    let N : ℝ := ((Fintype.card ι + Fintype.card κ : ℕ) : ℝ)
    let R : ℝ := infNorm C + γ
    let α : ℝ := Real.sqrt N * R
    let X₀ : Matrix ι κ ℝ := clvrInitPlan ι κ
    let XStar : Matrix ι κ ℝ := regOptPlan C γ a b
    clvrExpect (fun ω ↦
        regObj C γ (clvrAvgPlan C γ α a b X₀ K ω) - regObj C γ XStar) ≤
        128 * N ^ 2 * R ^ 2 / (γ * (K : ℝ) ^ 2) ∧
      clvrExpect (fun ω ↦
        ‖margOp (clvrAvgPlan C γ α a b X₀ K ω) - pairToVec a b‖) ≤
        1152 * N * Real.sqrt N * R / (γ * (K : ℝ) ^ 2) := by
  intro N R α X₀ XStar
  have : Nonempty ι := ha.nonempty; have : Nonempty κ := hb.nonempty
  have hNpos : 0 < N := Nat.cast_pos.2 (Nat.add_pos_left Fintype.card_pos _)
  have hNge1 : 1 ≤ N := by
    simpa [N] using (Nat.cast_le (α := ℝ)).2 (Nat.add_pos_left Fintype.card_pos _)
  have hRpos : 0 < R := add_pos_of_nonneg_of_pos (infNorm_nonneg C) hγ
  have hα : 0 < α := mul_pos (Real.sqrt_pos.2 hNpos) hRpos
  obtain ⟨lamStar, muStar, hopt, hdual, hlam_bd, hmu_bd, _⟩ :=
    exists_optimal_dual_bounded hC hγ ha hb
  have hR₂ : ‖pairToVec lamStar muStar‖ ≤ α :=
    norm_pairToVec_le_of_abs_le hRpos.le hlam_bd hmu_bd
  have hXnorm : ‖XStar - X₀‖ ^ 2 ≤ 1 :=
    norm_sq_clvrInitPlan_sub_le ha hb (regOptPlan_mem_transportPolytope C hγ ha hb)
  have hstep : γ ≤ 64 * α * Real.sqrt N := by
    have hsq : Real.sqrt N * Real.sqrt N = N := Real.mul_self_sqrt hNpos.le
    have h1 : γ ≤ 64 * (N * R) := by
      have := le_mul_of_one_le_left hRpos.le hNge1
      nlinarith [infNorm_nonneg C, mul_pos hNpos hRpos]
    linarith [show 64 * α * Real.sqrt N = 64 * (N * R) by
      dsimp [α]; linear_combination 64 * R * hsq]
  obtain ⟨_, _, hquad⟩ := clvr_convergence_general C hγ hα ha hb X₀ hK hopt hdual hR₂
  obtain ⟨hobj, hres⟩ := hquad hstep
  have hden : 0 < γ * (K : ℝ) ^ 2 := mul_pos hγ (sq_pos_of_pos (Nat.cast_pos.2 hK))
  refine ⟨hobj.trans (div_le_div_of_nonneg_right ?_ hden.le),
    hres.trans (div_le_div_of_nonneg_right ?_ hden.le)⟩
  · have hα_sq : α ^ 2 = N * R ^ 2 := by dsimp [α]; rw [mul_pow, Real.sq_sqrt hNpos.le]
    have hassoc : 128 * N * (N * R ^ 2) = 128 * N ^ 2 * R ^ 2 := by ring
    rw [hα_sq, hassoc]; nlinarith [mul_pos (sq_pos_of_pos hNpos) (sq_pos_of_pos hRpos), hXnorm]
  · have h1 : α * ‖XStar - X₀‖ ^ 2 / 2 + 2 * (α ^ 2 + α ^ 2) / α ≤ (9 / 2 : ℝ) * α := by
      have h2 : 2 * (α ^ 2 + α ^ 2) / α = 4 * α := by field_simp [hα.ne']; ring
      nlinarith
    calc 256 * N * (α * ‖XStar - X₀‖ ^ 2 / 2 + 2 * (α ^ 2 + α ^ 2) / α)
        ≤ 256 * N * ((9 / 2 : ℝ) * α) := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = 1152 * N * Real.sqrt N * R := by dsimp [α]; ring

end Convergence

/-! ### Rounded CLVR algorithm and expected `ε`-optimal OT (Theorem 3.8) -/

section ApproxOT

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- Rounded CLVR transportation plan (Algorithm 4 instantiated with Algorithm 6):
runs `K` steps of Algorithm 6 with `γ = eps / 3`, `α = √(n + m) (‖C‖_∞ + γ)` and projects onto
`Matrix.transportPolytope a b` via `roundPlan`. -/
def approxOTClvr (C : Matrix ι κ ℝ) (a : ι → ℝ) (b : κ → ℝ) (eps : ℝ)
    (K : ℕ) (ω : Fin K → Bool) : Matrix ι κ ℝ :=
  let γ := eps / 3
  let α := Real.sqrt ((Fintype.card ι + Fintype.card κ : ℕ) : ℝ) * (infNorm C + γ)
  roundPlan (clvrAvgPlan C γ α a b (clvrInitPlan ι κ) K ω) a b

theorem approxOT_clvr_def (C : Matrix ι κ ℝ) (a : ι → ℝ) (b : κ → ℝ) (eps : ℝ)
    (K : ℕ) (ω : Fin K → Bool) :
    approxOTClvr C a b eps K ω =
      roundPlan (clvrAvgPlan C (eps / 3)
        (Real.sqrt ((Fintype.card ι + Fintype.card κ : ℕ) : ℝ) * (infNorm C + eps / 3))
        a b (clvrInitPlan ι κ) K ω) a b := (rfl)

/-- Feasibility of `approxOTClvr` in `Matrix.transportPolytope a b` for every trajectory `ω`. -/
theorem approxOT_clvr_mem_transportPolytope (C : Matrix ι κ ℝ) {a : ι → ℝ} {b : κ → ℝ}
    (ha : isSimplexVec a) (hb : isSimplexVec b) {eps : ℝ} (heps : 0 < eps)
    (K : ℕ) (ω : Fin K → Bool) :
    approxOTClvr C a b eps K ω ∈ Matrix.transportPolytope a b := by
  have : Nonempty ι := ha.nonempty; have : Nonempty κ := hb.nonempty
  have hγ : 0 < eps / 3 := by positivity
  have hα : 0 < Real.sqrt ((Fintype.card ι + Fintype.card κ : ℕ) : ℝ) * (infNorm C + eps / 3) :=
    mul_pos (Real.sqrt_pos.2 (Nat.cast_pos.2 (Nat.add_pos_left Fintype.card_pos _)))
      (add_pos_of_nonneg_of_pos (infNorm_nonneg C) hγ)
  exact roundPlan_mem_transportPolytope
    (clvrAvgPlan_nonneg C hγ.le hα a b (clvrInitPlan ι κ) K ω) ha hb

private lemma clvr_expected_eps_optimal_of_bound {C : Matrix ι κ ℝ} (hC : ∀ i j, 0 ≤ C i j)
    {a : ι → ℝ} {b : κ → ℝ} (ha : isSimplexVec a) (hb : isSimplexVec b)
    {eps : ℝ} (heps : 0 < eps) {K : ℕ}
    (hK : 96 * ((Fintype.card ι + Fintype.card κ : ℕ) : ℝ) * (infNorm C + eps / 3) ≤
      eps * (K : ℝ)) :
    ∀ XStar ∈ Matrix.transportPolytope a b,
      clvrExpect (fun ω ↦ otCost C (approxOTClvr C a b eps K ω)) - eps ≤ otCost C XStar := by
  intro XStar hXStar
  have : Nonempty ι := ha.nonempty; have : Nonempty κ := hb.nonempty
  set N : ℝ := ((Fintype.card ι + Fintype.card κ : ℕ) : ℝ)
  have hNpos : 0 < N := Nat.cast_pos.2 (Nat.add_pos_left Fintype.card_pos _)
  set γ : ℝ := eps / 3; set R : ℝ := infNorm C + γ; set α : ℝ := Real.sqrt N * R
  have hγ : 0 < γ := by positivity
  have hRpos : 0 < R := add_pos_of_nonneg_of_pos (infNorm_nonneg C) hγ
  have hα : 0 < α := mul_pos (Real.sqrt_pos.2 hNpos) hRpos
  have hKpos_real : (0 : ℝ) < (K : ℝ) := by
    have h96 : 0 < 96 * N * R := by positivity
    nlinarith
  have hKpos : 0 < K := Nat.cast_pos.1 hKpos_real
  set XReg := regOptPlan C γ a b
  have hreg_le : regObj C γ XReg ≤ otCost C XStar + γ / 2 := by
    have hmin := isMinOn_iff.1 (isMinOn_regObj_regOptPlan C hγ ha hb) XStar hXStar
    have hsq := sum_sq_le_one_of_mem_transportPolytope ha hXStar
    simp only [regObj_def] at hmin ⊢; nlinarith [half_pos hγ]
  have hpath : ∀ ω : Fin K → Bool,
      otCost C (approxOTClvr C a b eps K ω) - otCost C XStar ≤
        γ / 2 + (regObj C γ (clvrAvgPlan C γ α a b (clvrInitPlan ι κ) K ω) - regObj C γ XReg) +
          2 * Real.sqrt N * infNorm C *
            ‖margOp (clvrAvgPlan C γ α a b (clvrInitPlan ι κ) K ω) - pairToVec a b‖ := fun ω ↦ by
    set Xavg := clvrAvgPlan C γ α a b (clvrInitPlan ι κ) K ω
    have hround := otCost_roundPlan_sub_le C
      (clvrAvgPlan_nonneg C hγ.le hα a b (clvrInitPlan ι κ) K ω) ha hb
    have hround_norm : otCost C (approxOTClvr C a b eps K ω) - otCost C Xavg ≤
        2 * Real.sqrt N * infNorm C * ‖margOp Xavg - pairToVec a b‖ :=
      (hround.trans (mul_le_mul_of_nonneg_left (l1_marginal_err_le_sqrt_mul_norm Xavg a b)
        (mul_nonneg zero_le_two (infNorm_nonneg C)))).trans_eq (by ring)
    have hreg_avg : otCost C Xavg ≤ regObj C γ Xavg := by
      rw [regObj_def]
      linarith [show 0 ≤ (γ / 2) * ∑ i, ∑ j, (Xavg i j) ^ 2 from mul_nonneg (half_pos hγ).le
        (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
    linarith
  have hex := clvrExpect_mono hpath
  rw [clvrExpect_add, clvrExpect_add, clvrExpect_const, clvrExpect_mul_left] at hex
  obtain ⟨hconv_obj, hconv_res⟩ := clvr_convergence hC hγ ha hb hKpos
  have hobj_bd : clvrExpect (fun ω ↦
      regObj C γ (clvrAvgPlan C γ α a b (clvrInitPlan ι κ) K ω) - regObj C γ XReg) ≤
      384 * N ^ 2 * R ^ 2 / (eps * (K : ℝ) ^ 2) :=
    hconv_obj.trans_eq (by dsimp [γ]; field_simp [heps.ne', hKpos_real.ne']; ring)
  have hres_bd : 2 * Real.sqrt N * infNorm C *
      clvrExpect (fun ω ↦
        ‖margOp (clvrAvgPlan C γ α a b (clvrInitPlan ι κ) K ω) - pairToVec a b‖) ≤
      6912 * N ^ 2 * R ^ 2 / (eps * (K : ℝ) ^ 2) := by
    have h1 := mul_le_mul_of_nonneg_left hconv_res
      (mul_nonneg (mul_nonneg zero_le_two (Real.sqrt_nonneg N)) (infNorm_nonneg C))
    have h2 : 2 * Real.sqrt N * infNorm C * (1152 * N * Real.sqrt N * R / (γ * (K : ℝ) ^ 2)) =
        6912 * N ^ 2 * infNorm C * R / (eps * (K : ℝ) ^ 2) := by
      have hsq : Real.sqrt N * Real.sqrt N = N := Real.mul_self_sqrt hNpos.le
      dsimp [γ]
      calc 2 * Real.sqrt N * infNorm C * (1152 * N * Real.sqrt N * R / ((eps / 3) * (K : ℝ) ^ 2))
          = 6912 * N * (Real.sqrt N * Real.sqrt N) * infNorm C * R / (eps * (K : ℝ) ^ 2) := by
            field_simp [heps.ne', hKpos_real.ne']; ring
        _ = 6912 * N ^ 2 * infNorm C * R / (eps * (K : ℝ) ^ 2) := by rw [hsq]; ring
    have h3 : 6912 * N ^ 2 * infNorm C * R / (eps * (K : ℝ) ^ 2) ≤
        6912 * N ^ 2 * R ^ 2 / (eps * (K : ℝ) ^ 2) := by
      refine div_le_div_of_nonneg_right ?_ (by positivity)
      have hCR : infNorm C ≤ R := by dsimp [R]; linarith [hγ]
      nlinarith [mul_pos (sq_pos_of_pos hNpos) hRpos]
    exact h1.trans (h2.le.trans h3)
  have hcomb : 384 * N ^ 2 * R ^ 2 / (eps * (K : ℝ) ^ 2) +
      6912 * N ^ 2 * R ^ 2 / (eps * (K : ℝ) ^ 2) ≤ 5 / 6 * eps := by
    have hsq_K : 9216 * N ^ 2 * R ^ 2 ≤ eps ^ 2 * (K : ℝ) ^ 2 := by
      have hpow := pow_le_pow_left₀ (by positivity) hK 2
      linarith [show (96 * N * R) ^ 2 = 9216 * N ^ 2 * R ^ 2 by ring,
        show (eps * (K : ℝ)) ^ 2 = eps ^ 2 * (K : ℝ) ^ 2 by ring]
    have hdiv : 7296 * N ^ 2 * R ^ 2 / (eps * (K : ℝ) ^ 2) ≤ 5 / 6 * eps := by
      rw [div_le_iff₀ (by positivity)]; nlinarith
    linarith [add_div (384 * N ^ 2 * R ^ 2) (6912 * N ^ 2 * R ^ 2) (eps * (K : ℝ) ^ 2),
      show (384 * N ^ 2 * R ^ 2 + 6912 * N ^ 2 * R ^ 2) / (eps * (K : ℝ) ^ 2) =
        7296 * N ^ 2 * R ^ 2 / (eps * (K : ℝ) ^ 2) by ring]
  rw [clvrExpect_sub, clvrExpect_const] at hex; linarith [show γ / 2 = eps / 6 by dsimp [γ]; ring]

/-- **Theorem 3.8 (`main.tex:522-528`)**: running Algorithm 6 for `K` iterations of order
`(n + m) (‖C‖_∞ + ε) / ε` and rounding via `roundPlan` yields an expected `ε`-optimal feasible
transportation plan. -/
theorem clvr_expected_eps_optimal {C : Matrix ι κ ℝ} (hC : ∀ i j, 0 ≤ C i j)
    {a : ι → ℝ} {b : κ → ℝ} (ha : isSimplexVec a) (hb : isSimplexVec b)
    {eps : ℝ} (heps : 0 < eps) {K : ℕ}
    (hK : 96 * ((Fintype.card ι + Fintype.card κ : ℕ) : ℝ) * (infNorm C + eps) ≤ eps * (K : ℝ)) :
    ∀ XStar ∈ Matrix.transportPolytope a b,
      clvrExpect (fun ω ↦ otCost C (approxOTClvr C a b eps K ω)) - eps ≤ otCost C XStar := by
  have hK' : 96 * ((Fintype.card ι + Fintype.card κ : ℕ) : ℝ) * (infNorm C + eps / 3) ≤
      eps * (K : ℝ) := by
    nlinarith [show (0 : ℝ) ≤ (Fintype.card ι + Fintype.card κ : ℕ) from Nat.cast_nonneg _]
  exact clvr_expected_eps_optimal_of_bound hC ha hb heps hK'

/-- **Theorem 3.8 (min-complexity form matching `main.tex:522-528`)**: `approxOTClvr` returns
an expected `ε`-optimal feasible transport plan whenever
`K ≥ min (128 (n + m)^{3/2} ‖C‖_∞^2 / ε^2, 128 (n + m) ‖C‖_∞ / ε)`. -/
theorem clvr_expected_eps_optimal_min {C : Matrix ι κ ℝ} (hC : ∀ i j, 0 ≤ C i j)
    {a : ι → ℝ} {b : κ → ℝ} (ha : isSimplexVec a) (hb : isSimplexVec b)
    {eps : ℝ} (heps : 0 < eps) {K : ℕ}
    (hK : min
      (128 * ((Fintype.card ι + Fintype.card κ : ℕ) : ℝ) ^ (3 / 2 : ℝ) *
        (infNorm C) ^ 2 / eps ^ 2)
      (128 * ((Fintype.card ι + Fintype.card κ : ℕ) : ℝ) * infNorm C / eps) ≤ (K : ℝ)) :
    ∀ XStar ∈ Matrix.transportPolytope a b,
      clvrExpect (fun ω ↦ otCost C (approxOTClvr C a b eps K ω)) - eps ≤ otCost C XStar := by
  intro XStar hXStar
  by_cases hC_le : infNorm C ≤ eps
  · have hpath : ∀ ω : Fin K → Bool,
        otCost C (approxOTClvr C a b eps K ω) - eps ≤ otCost C XStar := fun ω ↦ by
      linarith [otCost_sub_le_infNorm hC ha
        (approxOT_clvr_mem_transportPolytope C ha hb heps K ω) hXStar]
    have hex := clvrExpect_mono hpath
    simp only [clvrExpect_sub, clvrExpect_const] at hex; exact hex
  · push Not at hC_le
    have : Nonempty ι := ha.nonempty; have : Nonempty κ := hb.nonempty
    set N : ℝ := ((Fintype.card ι + Fintype.card κ : ℕ) : ℝ)
    have hNge2 : 2 ≤ N := by
      simpa [N] using (Nat.cast_le (α := ℝ)).2 (Nat.add_le_add Fintype.card_pos Fintype.card_pos)
    have hNpos : 0 < N := by linarith
    have hN_rpow : N ^ (3 / 2 : ℝ) = N * Real.sqrt N := by
      rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hNpos, Real.rpow_one,
        Real.sqrt_eq_rpow]
    have hsqrt_gt1 : 1 < Real.sqrt N := by rw [Real.lt_sqrt zero_le_one]; linarith
    have hmin_eq : min (128 * N ^ (3 / 2 : ℝ) * (infNorm C) ^ 2 / eps ^ 2)
        (128 * N * infNorm C / eps) = 128 * N * infNorm C / eps := by
      rw [hN_rpow]; refine min_eq_right ?_
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have hmul : eps < Real.sqrt N * infNorm C := by nlinarith
      have hpos1 : 0 ≤ 128 * N * infNorm C * eps :=
        mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hNpos.le) (infNorm_nonneg C)) heps.le
      calc 128 * N * infNorm C * eps ^ 2 = (128 * N * infNorm C * eps) * eps := by ring
        _ ≤ (128 * N * infNorm C * eps) * (Real.sqrt N * infNorm C) :=
            mul_le_mul_of_nonneg_left hmul.le hpos1
        _ = 128 * (N * Real.sqrt N) * (infNorm C) ^ 2 * eps := by ring
    rw [hmin_eq, div_le_iff₀ heps] at hK
    have hK' : 96 * N * (infNorm C + eps / 3) ≤ eps * (K : ℝ) := by
      have : 96 * (infNorm C + eps / 3) ≤ 128 * infNorm C := by linarith
      nlinarith
    exact clvr_expected_eps_optimal_of_bound hC ha hb heps hK' XStar hXStar

end ApproxOT

end Papers.arxiv_2307_00321
