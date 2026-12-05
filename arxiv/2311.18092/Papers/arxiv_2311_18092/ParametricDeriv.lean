module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mihailo Stojnic, "Fully lifted
   interpolating comparisons of bilinearly indexed random processes", arXiv:2311.18092,
   https://arxiv.org/abs/2311.18092. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Basic.Real.Sign
public import Papers.arxiv_2311_18092.Reweighting

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Directional Shift Derivatives and Parametric Time Differentiation of the Moment Cascade

Directional derivatives of `boltzmannWeight`, `innerPartition`, and `zetaCascade` along affine
perturbations, together with interior parametric $t$-differentiation ($t \in (0, 1)$) of
`zetaCascade` and the coordinatewise expectation decomposition of $\frac{d}{dt}\psi$ from
`arXiv:2311.18092v1` (`nflgscompxy.tex`), proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2311_18092.prod_ratio_mVec`, `Papers.arxiv_2311_18092.bilinearProcess_add_smul`,
  `Papers.arxiv_2311_18092.hasDerivAt_boltzmannWeight_dir`,
  `Papers.arxiv_2311_18092.hasDerivAt_innerPartition_rpow_dir`,
  `Papers.arxiv_2311_18092.hasDerivAt_zetaCascade_dir`,
  `Papers.arxiv_2311_18092.hasDerivAt_zetaCascade_rpow_dir`,
  `Papers.arxiv_2311_18092.hasDerivAt_zetaCascade_rpow_update_of_lt`.
- `Papers.arxiv_2311_18092.bilinearProcessTimeDeriv`, `Papers.arxiv_2311_18092.termTGEntry`,
  `Papers.arxiv_2311_18092.termTk1`, `Papers.arxiv_2311_18092.termTk2`,
  `Papers.arxiv_2311_18092.termTk3`, `Papers.arxiv_2311_18092.hasDerivAt_zetaCascade_time`,
  `Papers.arxiv_2311_18092.hasDerivAt_psiInterp_decomp`.

## Source correspondence

- `arXiv:2311.18092v1` (`nflgscompxy.tex`): `\label{eq:rthlev2genanal9}`–
  `\label{eq:rthlev2genanal14}`, `\label{eq:rthlev2genanal33}`–`\label{eq:rthlev2genanal36}`.
- Source discrepancies: None.
-/

@[expose] public section

namespace Papers.arxiv_2311_18092

open MeasureTheory ProbabilityTheory Real Filter Topology
open scoped BigOperators ENNReal InnerProductSpace Matrix NNReal

local instance instFirstCountableMatrixParamDeriv {m n : ℕ} :
    FirstCountableTopology (Matrix (Fin m) (Fin n) ℝ) :=
  inferInstanceAs (FirstCountableTopology (Fin m → Fin n → ℝ))

local notation "Mat" m:max n:max => Matrix (Fin m) (Fin n) ℝ
local notation "Lev" m:max n:max r:max => Fin (r + 1) → LevelSample m n
local notation "CFn" m:max n:max r:max => Mat m n → Lev m n r → ℝ
local notation "HTEB" => HasTailExpBound
local notation "upd" => Function.update

private lemma hteb_sum {m n r k : ℕ} {ι : Type*} [Fintype ι] {F : ι → CFn m n r}
    (h : ∀ i, HTEB k (F i)) : HTEB k (fun G U ↦ ∑ i, F i G U) :=
  HasTailExpBound.finset_sum Finset.univ fun i _ ↦ h i
private lemma mul_exp_mul_mul_exp {K₁ K₂ A₁ A₂ : ℝ} :
    K₁ * Real.exp A₁ * (K₂ * Real.exp A₂) = (K₁ * K₂) * Real.exp (A₁ + A₂) := by
  rw [Real.exp_add]; ring
private lemma inner_euclidean_eq_sum {d : ℕ} (u v : EuclideanSpace ℝ (Fin d)) :
    ⟪u, v⟫_ℝ = ∑ i : Fin d, u.ofLp i * v.ofLp i := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct]
  exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
private lemma div_abs_eq_sign {s : ℝ} (hs : s ≠ 0) : s / |s| = Real.sign s := by
  rcases lt_or_gt_of_ne hs with h | h
  · rw [abs_of_neg h, Real.sign_of_neg h, div_neg, div_self hs]
  · rw [abs_of_pos h, Real.sign_of_pos h, div_self hs]
private lemma ioo_half_nhds {t : ℝ} (ht : t ∈ Set.Ioo 0 1) :
    0 < t / 2 ∧ (1 + t) / 2 < 1 ∧ Set.Icc (t / 2) ((1 + t) / 2) ∈ 𝓝 t :=
  ⟨by linarith [ht.1], by linarith [ht.2], Icc_mem_nhds (by linarith [ht.1]) (by linarith [ht.2])⟩

/-! ### 1. Telescoping ratio product and base field derivatives -/

/-- Telescoping product of consecutive ratio exponents `mVec (v + 1) / mVec v` across `Fin k`. -/
lemma prod_ratio_mVec {r : ℕ} (mVec : Fin (r + 2) → ℝ)
    (hm_ne : ∀ j : Fin (r + 1), mVec j.castSucc ≠ 0) (k : ℕ) (hk : k ≤ r + 1) :
    (∏ v : Fin k, (mVec ⟨v.1 + 1, by omega⟩ / mVec ⟨v.1, by omega⟩)) =
      mVec ⟨k, Nat.lt_succ_of_le hk⟩ / mVec 0 := by
  induction k with
  | zero => simpa using (div_self (hm_ne 0)).symm
  | succ k ih =>
    rw [Fin.prod_univ_castSucc]; simp only [Fin.val_castSucc, Fin.val_last]
    rw [ih (Nat.le_of_succ_le hk), mul_comm]; exact div_mul_div_cancel₀ (hm_ne ⟨k, hk⟩)

/-- Envelope subadditivity for perturbations `(G + ε • ΔG, U + ε • ΔU)` with `|ε| ≤ 1`. -/
lemma tailL1Norm_add_smul_le_of_abs_le_one {m n r : ℕ} (k : ℕ) {ε : ℝ} (hε : |ε| ≤ 1)
    (G ΔG : Mat m n) (U ΔU : Lev m n r) :
    tailL1Norm k (G + ε • ΔG) (U + ε • ΔU) ≤ tailL1Norm k G U + tailL1Norm k ΔG ΔU :=
  (tailL1Norm_add_smul_le k G ΔG U ΔU ε).trans
    (by linarith [mul_le_of_le_one_left (tailL1Norm_nonneg k ΔG ΔU) hε])

section BaseFieldDerivs
variable {I₁ I₂ : Type*} {n m r : ℕ}
  (x : I₁ → EuclideanSpace ℝ (Fin n)) (y : I₂ → EuclideanSpace ℝ (Fin m))
local notation "BP" => bilinearProcess x y
local notation "BW" => boltzmannWeight x y

/-- Affine linearity of `bilinearProcess` under joint perturbations `(G + ε • ΔG, U + ε • ΔU)`. -/
lemma bilinearProcess_add_smul (t ε : ℝ) (G ΔG : Mat m n) (U ΔU : Lev m n r) (i₁ : I₁) (i₂ : I₂) :
    BP t (G + ε • ΔG) (U + ε • ΔU) i₁ i₂ = BP t G U i₁ i₂ + ε * BP t ΔG ΔU i₁ i₂ := by
  have hG : ⟪y i₂, (G + ε • ΔG).toEuclideanLin (x i₁)⟫_ℝ =
      ⟪y i₂, G.toEuclideanLin (x i₁)⟫_ℝ + ε * ⟪y i₂, ΔG.toEuclideanLin (x i₁)⟫_ℝ := by
    simp only [inner_toEuclideanLin_eq_sum, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  simp only [bilinearProcess_def, hG, Pi.add_apply, Pi.smul_apply, Prod.fst_add, Prod.snd_add,
    Prod.smul_fst, Prod.smul_snd, smul_eq_mul, Finset.sum_add_distrib, ← Finset.smul_sum,
    ← Finset.mul_sum, inner_add_right, inner_add_left, real_inner_smul_right,
    real_inner_smul_left]; ring

private lemma hasDerivAt_bilinearProcess_dir (t : ℝ) (G ΔG : Mat m n) (U ΔU : Lev m n r)
    (i₁ : I₁) (i₂ : I₂) (ε₀ : ℝ) :
    HasDerivAt (fun ε : ℝ ↦ BP t (G + ε • ΔG) (U + ε • ΔU) i₁ i₂) (BP t ΔG ΔU i₁ i₂) ε₀ := by
  simp_rw [bilinearProcess_add_smul]; simpa only [zero_add, one_mul, id_eq] using
    (hasDerivAt_const ε₀ (BP t G U i₁ i₂)).fun_add ((hasDerivAt_id ε₀).mul_const _)

/-- Directional derivative of `boltzmannWeight` along `(G + ε • ΔG, U + ε • ΔU)` at `ε₀`. -/
theorem hasDerivAt_boltzmannWeight_dir (β t : ℝ) (G ΔG : Mat m n) (U ΔU : Lev m n r)
    (i₁ : I₁) (i₂ : I₂) (ε₀ : ℝ) :
    HasDerivAt (fun ε : ℝ ↦ BW β t (G + ε • ΔG) (U + ε • ΔU) i₁ i₂)
      (BW β t (G + ε₀ • ΔG) (U + ε₀ • ΔU) i₁ i₂ * (β * BP t ΔG ΔU i₁ i₂)) ε₀ := by
  simp_rw [boltzmannWeight_def]
  exact ((hasDerivAt_bilinearProcess_dir x y t G ΔG U ΔU i₁ i₂ ε₀).const_mul β).exp

/-- Pointwise time derivative $\frac{d}{dt} D_0^{(i_1, i_2)}(t)$ of `bilinearProcess` on `(0,1)`. -/
noncomputable def bilinearProcessTimeDeriv (t : ℝ) (G : Mat m n) (U : Lev m n r)
    (i₁ : I₁) (i₂ : I₂) : ℝ :=
  (1 / (2 * Real.sqrt t)) * ⟪y i₂, G.toEuclideanLin (x i₁)⟫_ℝ -
    (1 / (2 * Real.sqrt (1 - t))) * ‖x i₁‖ * ⟪y i₂, ∑ k : Fin (r + 1), (U k).2.1⟫_ℝ +
    (1 / (2 * Real.sqrt t)) * ‖x i₁‖ * ‖y i₂‖ * (∑ k : Fin (r + 1), (U k).1) -
    (1 / (2 * Real.sqrt (1 - t))) * ‖y i₂‖ * ⟪∑ k : Fin (r + 1), (U k).2.2, x i₁⟫_ℝ
lemma bilinearProcessTimeDeriv_def (t : ℝ) (G : Mat m n) (U : Lev m n r) (i₁ : I₁) (i₂ : I₂) :
    bilinearProcessTimeDeriv x y t G U i₁ i₂ =
      (1 / (2 * Real.sqrt t)) * ⟪y i₂, G.toEuclideanLin (x i₁)⟫_ℝ -
        (1 / (2 * Real.sqrt (1 - t))) * ‖x i₁‖ * ⟪y i₂, ∑ k : Fin (r + 1), (U k).2.1⟫_ℝ +
        (1 / (2 * Real.sqrt t)) * ‖x i₁‖ * ‖y i₂‖ * (∑ k : Fin (r + 1), (U k).1) -
        (1 / (2 * Real.sqrt (1 - t))) * ‖y i₂‖ * ⟪∑ k : Fin (r + 1), (U k).2.2, x i₁⟫_ℝ := rfl

private lemma bilinearProcessTimeDeriv_eq_sub (t : ℝ) (G : Mat m n) (U : Lev m n r)
    (i₁ : I₁) (i₂ : I₂) : bilinearProcessTimeDeriv x y t G U i₁ i₂ =
      (1 / (2 * Real.sqrt t)) * BP 1 G U i₁ i₂ -
        (1 / (2 * Real.sqrt (1 - t))) * BP 0 G U i₁ i₂ := by
  rw [bilinearProcessTimeDeriv_def, bilinearProcess_def, bilinearProcess_def]
  simp only [sub_self, sub_zero, Real.sqrt_zero, Real.sqrt_one]; ring

/-- At any fixed parameter `t : ℝ`, `bilinearProcessTimeDeriv` satisfies `HasTailExpBound 0`. -/
theorem hasTailExpBound_bilinearProcessTimeDeriv (t : ℝ) (i₁ : I₁) (i₂ : I₂) :
    HTEB 0 (fun G (U : Lev m n r) ↦ bilinearProcessTimeDeriv x y t G U i₁ i₂) := by
  have hbp (τ : ℝ) : HTEB 0 (fun G (U : Lev m n r) ↦ BP τ G U i₁ i₂) := by
    obtain ⟨K, hK, hb⟩ :=
      abs_bilinearProcess_le_fixed (r := r) (fun _ : Unit ↦ x i₁) (fun _ : Unit ↦ y i₂) τ
    refine ⟨(continuous_bilinearProcess (r := r) x y i₁ i₂).comp
        (continuous_const.prodMk continuous_id), K, 1, hK, zero_le_one, fun G U ↦ ?_⟩
    have h1 : |BP τ G U i₁ i₂| ≤ K * tailL1Norm 0 G U := by
      simpa only [bilinearProcess_def] using hb G U () ()
    rw [one_mul]; exact h1.trans (mul_le_mul_of_nonneg_left
      ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)) hK)
  simp_rw [bilinearProcessTimeDeriv_eq_sub]; exact ((hbp 1).const_mul _).sub ((hbp 0).const_mul _)

/-- Interior time derivative of `bilinearProcess` at `t ∈ Set.Ioo 0 1`. -/
theorem hasDerivAt_bilinearProcess_time {t : ℝ} (ht : t ∈ Set.Ioo 0 1) (G : Mat m n)
    (U : Lev m n r) (i₁ : I₁) (i₂ : I₂) :
    HasDerivAt (fun τ : ℝ ↦ BP τ G U i₁ i₂) (bilinearProcessTimeDeriv x y t G U i₁ i₂) t := by
  have hd1 : HasDerivAt Real.sqrt (1 / (2 * Real.sqrt t)) t := Real.hasDerivAt_sqrt ht.1.ne'
  have hd2 : HasDerivAt (fun τ : ℝ ↦ Real.sqrt (1 - τ)) (-(1 / (2 * Real.sqrt (1 - t)))) t := by
    convert ((hasDerivAt_const t (1 : ℝ)).fun_sub (hasDerivAt_id' t)).sqrt
      (sub_pos.mpr ht.2).ne' using 1; ring
  simp_rw [bilinearProcess_def]
  convert ((((hd1.mul_const _).fun_add ((hd2.mul_const _).mul_const _)).fun_add
    (((hd1.mul_const _).mul_const _).mul_const _)).fun_add ((hd2.mul_const _).mul_const _)) using 1
  rw [bilinearProcessTimeDeriv_def]; ring

private lemma abs_bilinearProcessTimeDeriv_le_Icc [Finite I₁] [Finite I₂] {a b : ℝ}
    (ha : 0 < a) (hb : b < 1) : ∃ K : ℝ, 0 ≤ K ∧ ∀ τ ∈ Set.Icc a b,
      ∀ (G : Mat m n) (U : Lev m n r) (i₁ : I₁) (i₂ : I₂),
        |bilinearProcessTimeDeriv x y τ G U i₁ i₂| ≤ K * tailL1Norm 0 G U := by
  obtain ⟨K₀, _, hb₀⟩ := abs_bilinearProcess_le (r := r) x y
  have h1mb : 0 < 1 - b := sub_pos.mpr hb
  refine ⟨(1 / (2 * Real.sqrt a) + 1 / (2 * Real.sqrt (1 - b))) * K₀, by positivity,
    fun τ hτ G U i₁ i₂ ↦ ?_⟩
  have hc₁ : 0 ≤ 1 / (2 * Real.sqrt τ) := by positivity
  have hc₂ : 0 ≤ 1 / (2 * Real.sqrt (1 - τ)) := by positivity
  have hc₁_le := one_div_le_one_div_of_le (mul_pos zero_lt_two (Real.sqrt_pos.mpr ha))
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hτ.1) zero_le_two)
  have hc₂_le := one_div_le_one_div_of_le (mul_pos zero_lt_two (Real.sqrt_pos.mpr h1mb))
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (sub_le_sub_left hτ.2 1)) zero_le_two)
  rw [bilinearProcessTimeDeriv_eq_sub]; refine (abs_sub _ _).trans ?_
  rw [abs_mul (1 / (2 * Real.sqrt τ)), abs_mul (1 / (2 * Real.sqrt (1 - τ))),
    abs_of_nonneg hc₁, abs_of_nonneg hc₂]
  linarith [mul_le_mul hc₁_le (hb₀ 1 ⟨zero_le_one, le_rfl⟩ G U i₁ i₂) (abs_nonneg _)
    (by positivity), mul_le_mul hc₂_le (hb₀ 0 ⟨le_rfl, zero_le_one⟩ G U i₁ i₂) (abs_nonneg _)
    (by positivity)]
end BaseFieldDerivs

/-- Directional derivative of `(innerPartition ... i₁) ^ α` along `(G + ε • ΔG, U + ε • ΔU)`. -/
theorem hasDerivAt_innerPartition_rpow_dir {I₁ I₂ : Type*} [Fintype I₂] [Nonempty I₂]
    {n m r : ℕ} (x : I₁ → EuclideanSpace ℝ (Fin n)) (y : I₂ → EuclideanSpace ℝ (Fin m))
    (β t : ℝ) (G ΔG : Mat m n) (U ΔU : Lev m n r) (i₁ : I₁) (α ε₀ : ℝ) :
    HasDerivAt (fun ε : ℝ ↦ (innerPartition x y β t (G + ε • ΔG) (U + ε • ΔU) i₁) ^ α)
      (α * (innerPartition x y β t (G + ε₀ • ΔG) (U + ε₀ • ΔU) i₁) ^ (α - 1) *
        ∑ p₂ : I₂, boltzmannWeight x y β t (G + ε₀ • ΔG) (U + ε₀ • ΔU) i₁ p₂ *
          (β * bilinearProcess x y t ΔG ΔU i₁ p₂)) ε₀ := by
  simp_rw [innerPartition_def]; exact (Real.hasDerivAt_rpow_const (p := α)
    (Or.inl (innerPartition_pos x y β t (G + ε₀ • ΔG) (U + ε₀ • ΔU) i₁).ne')).comp ε₀
    (HasDerivAt.fun_sum fun p₂ _ ↦ hasDerivAt_boltzmannWeight_dir x y β t G ΔG U ΔU i₁ p₂ ε₀)

private noncomputable abbrev timeBase {I₁ I₂ : Type*} [Fintype I₁] [Fintype I₂] {n m r : ℕ}
    (x : I₁ → EuclideanSpace ℝ (Fin n)) (y : I₂ → EuclideanSpace ℝ (Fin m))
    (β s t : ℝ) (G' : Mat m n) (U' : Lev m n r) : ℝ :=
  ∑ i₁ : I₁, ∑ i₂ : I₂, (innerPartition x y β t G' U' i₁) ^ (s - 1) *
    boltzmannWeight x y β t G' U' i₁ i₂ * bilinearProcessTimeDeriv x y t G' U' i₁ i₂
private lemma hasTailExpBound_timeBaseTerm {I₁ I₂ : Type*} [Fintype I₂] [Nonempty I₂]
    {n m r : ℕ} (x : I₁ → EuclideanSpace ℝ (Fin n)) (y : I₂ → EuclideanSpace ℝ (Fin m))
    (β s t : ℝ) (i₁ : I₁) (i₂ : I₂) : HTEB 0 (fun (G' : Mat m n) (U' : Lev m n r) ↦
      (innerPartition x y β t G' U' i₁) ^ (s - 1) * boltzmannWeight x y β t G' U' i₁ i₂ *
        bilinearProcessTimeDeriv x y t G' U' i₁ i₂) :=
  ((hasTailExpBound_innerPartition_rpow x y β t i₁ (s - 1)).mul
    (hasTailExpBound_boltzmannWeight x y β t i₁ i₂)).mul
    (hasTailExpBound_bilinearProcessTimeDeriv x y t i₁ i₂)
private lemma hasTailExpBound_timeBase {I₁ I₂ : Type*} [Fintype I₁] [Fintype I₂] [Nonempty I₂]
    {n m r : ℕ} (x : I₁ → EuclideanSpace ℝ (Fin n)) (y : I₂ → EuclideanSpace ℝ (Fin m))
    (β s t : ℝ) : HTEB 0 (timeBase (r := r) x y β s t) :=
  hteb_sum fun i₁ ↦ hteb_sum fun i₂ ↦ hasTailExpBound_timeBaseTerm x y β s t i₁ i₂

/-! ### 2. Cascade directional derivatives, `t`-derivatives, and expectation decomposition -/

section FintypeCascade
variable {I₁ I₂ : Type*} [Fintype I₁] [Fintype I₂] {n m r : ℕ}
  (x : I₁ → EuclideanSpace ℝ (Fin n)) (y : I₂ → EuclideanSpace ℝ (Fin m))
  (p q mVec : Fin (r + 2) → ℝ) (β s t : ℝ)
local notation "RCh0" => rawChain x y p q mVec β s t 0 r le_rfl
local notation "ζCr" => zetaCascade x y p q mVec β s t r le_rfl
local notation "W₀" G':max U':max i₁:max i₂:max =>
  (innerPartition x y β t G' U' i₁) ^ (s - 1) * boltzmannWeight x y β t G' U' i₁ i₂

/-- Perturbing level `k₀` strictly below `k` leaves `(zetaCascade ... k hk) ^ α` constant. -/
theorem hasDerivAt_zetaCascade_rpow_update_of_lt {k : ℕ} (hk : k ≤ r) {k₀ : Fin (r + 1)}
    (hk₀ : k₀.1 < k) (G : Mat m n) (U : Lev m n r) (δu : LevelSample m n) (α ε₀ : ℝ) :
    HasDerivAt (fun ε : ℝ ↦
      (zetaCascade x y p q mVec β s t k hk G (upd U k₀ (U k₀ + ε • δu))) ^ α) 0 ε₀ := by
  simp_rw [zetaCascade_update_of_lt x y p q mVec β s t hk hk₀]; exact hasDerivAt_const ε₀ _

/-- Unnormalized matrix-entry expectation block for $T_{G,j}$ at `(i₁, i₂, j, a)` times `‖x i₁‖`. -/
noncomputable def termTGEntry (i₁ : I₁) (i₂ : I₂) (j : Fin m) (a : Fin n) : ℝ :=
  expectOuter p q fun G U ↦
    RCh0 (fun G' U' ↦ W₀ G' U' i₁ i₂ * ((y i₂).ofLp j * (x i₁).ofLp a * G' j a)) G U / ζCr G U
lemma termTGEntry_def (i₁ : I₁) (i₂ : I₂) (j : Fin m) (a : Fin n) :
    termTGEntry x y p q mVec β s t i₁ i₂ j a = expectOuter p q fun G U ↦
      RCh0 (fun G' U' ↦ W₀ G' U' i₁ i₂ * ((y i₂).ofLp j * (x i₁).ofLp a * G' j a)) G U / ζCr G U :=
  rfl
/-- Unnormalized level-`c` expectation block for $T_{k,1,j}$ at `(c, i₁, i₂, j)` times `‖x i₁‖`. -/
noncomputable def termTk1 (c : Fin (r + 1)) (i₁ : I₁) (i₂ : I₂) (j : Fin m) : ℝ :=
  expectOuter p q fun G U ↦
    RCh0 (fun G' U' ↦ W₀ G' U' i₁ i₂ * (‖x i₁‖ * (y i₂).ofLp j * (U' c).2.1.ofLp j)) G U / ζCr G U
lemma termTk1_def (c : Fin (r + 1)) (i₁ : I₁) (i₂ : I₂) (j : Fin m) :
    termTk1 x y p q mVec β s t c i₁ i₂ j = expectOuter p q fun G U ↦ RCh0
      (fun G' U' ↦ W₀ G' U' i₁ i₂ * (‖x i₁‖ * (y i₂).ofLp j * (U' c).2.1.ofLp j)) G U / ζCr G U :=
  rfl
/-- Unnormalized level-`c` block for $\|\mathbf{y}^{(i_2)}\|_2 T_{k,2}$ times `‖x i₁‖`. -/
noncomputable def termTk2 (c : Fin (r + 1)) (i₁ : I₁) (i₂ : I₂) (a : Fin n) : ℝ :=
  expectOuter p q fun G U ↦
    RCh0 (fun G' U' ↦ W₀ G' U' i₁ i₂ * (‖y i₂‖ * (x i₁).ofLp a * (U' c).2.2.ofLp a)) G U / ζCr G U
lemma termTk2_def (c : Fin (r + 1)) (i₁ : I₁) (i₂ : I₂) (a : Fin n) :
    termTk2 x y p q mVec β s t c i₁ i₂ a = expectOuter p q fun G U ↦ RCh0
      (fun G' U' ↦ W₀ G' U' i₁ i₂ * (‖y i₂‖ * (x i₁).ofLp a * (U' c).2.2.ofLp a)) G U / ζCr G U :=
  rfl
/-- Unnormalized level-`c` block for $\|\mathbf{y}^{(i_2)}\|_2 T_{k,3}$ times `‖x i₁‖`. -/
noncomputable def termTk3 (c : Fin (r + 1)) (i₁ : I₁) (i₂ : I₂) : ℝ :=
  expectOuter p q fun G U ↦
    RCh0 (fun G' U' ↦ W₀ G' U' i₁ i₂ * (‖x i₁‖ * ‖y i₂‖ * (U' c).1)) G U / ζCr G U
lemma termTk3_def (c : Fin (r + 1)) (i₁ : I₁) (i₂ : I₂) :
    termTk3 x y p q mVec β s t c i₁ i₂ = expectOuter p q fun G U ↦
      RCh0 (fun G' U' ↦ W₀ G' U' i₁ i₂ * (‖x i₁‖ * ‖y i₂‖ * (U' c).1)) G U / ζCr G U := rfl
end FintypeCascade

private noncomputable abbrev mProd {r : ℕ} (mVec : Fin (r + 2) → ℝ) (k : ℕ) (hk : k ≤ r) : ℝ :=
  ∏ v : Fin k, (mVec ⟨v.1 + 1, by omega⟩ / mVec ⟨v.1, by omega⟩)

section NonemptyCascade
variable {I₁ I₂ : Type*} [Fintype I₁] [Nonempty I₁] [Fintype I₂] [Nonempty I₂] {n m r : ℕ}
  (x : I₁ → EuclideanSpace ℝ (Fin n)) (y : I₂ → EuclideanSpace ℝ (Fin m))
  (p q mVec : Fin (r + 2) → ℝ) (β s : ℝ)
local notation "ζC" => zetaCascade x y p q mVec β s
local notation "RCh" => rawChain x y p q mVec β s
local notation "IP" => innerPartition x y β
local notation "BW" => boltzmannWeight x y β
local notation "BP" => bilinearProcess x y
local notation "BPT" => bilinearProcessTimeDeriv x y
local notation "TB" => timeBase x y β s

omit [Nonempty I₁] in
private lemma hasDerivAt_zeta_zero (hk : 0 ≤ r) {p₀ : ℝ}
    (τf : ℝ → ℝ) (Gf : ℝ → Mat m n) (Uf : ℝ → Lev m n r) (df : I₁ → I₂ → ℝ)
    (hd : ∀ i₁ i₂, HasDerivAt (fun q' ↦ BP (τf q') (Gf q') (Uf q') i₁ i₂) (df i₁ i₂) p₀) :
    HasDerivAt (fun q' ↦ ζC (τf q') 0 hk (Gf q') (Uf q'))
      (mProd mVec 0 hk * s * β * RCh (τf p₀) 0 0 hk (fun G' U' ↦ ∑ i₁ : I₁, ∑ i₂ : I₂,
        (IP (τf p₀) G' U' i₁) ^ (s - 1) * BW (τf p₀) G' U' i₁ i₂ * df i₁ i₂)
        (Gf p₀) (Uf p₀)) p₀ := by
  simp only [mProd, zetaCascade_zero, partitionZ_def, Finset.univ_eq_empty, Finset.prod_empty,
    one_mul, rawChain_zero]
  have hip (i₁ : I₁) : HasDerivAt (fun q' ↦ (IP (τf q') (Gf q') (Uf q') i₁) ^ s)
      (s * (IP (τf p₀) (Gf p₀) (Uf p₀) i₁) ^ (s - 1) *
        ∑ i₂ : I₂, BW (τf p₀) (Gf p₀) (Uf p₀) i₁ i₂ * (β * df i₁ i₂)) p₀ := by
    simp_rw [innerPartition_def, boltzmannWeight_def]; exact (Real.hasDerivAt_rpow_const (p := s)
      (Or.inl (innerPartition_pos x y β (τf p₀) (Gf p₀) (Uf p₀) i₁).ne')).comp p₀
        (HasDerivAt.fun_sum fun i₂ _ ↦ ((hd i₁ i₂).const_mul β).exp)
  convert HasDerivAt.fun_sum fun i₁ (_ : i₁ ∈ Finset.univ) ↦ hip i₁ using 1
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ ?_
  rw [Finset.mul_sum, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring

omit [Nonempty I₁] [Nonempty I₂] in
private noncomputable abbrev zetaDerivIntegrand {k : ℕ} (hk : k + 1 ≤ r) (τ : ℝ)
    (B : CFn m n r) : CFn m n r := fun G' U' ↦
  let idx : Fin (r + 1) := ⟨k, Nat.lt_succ_of_lt hk⟩; let hk' : k ≤ r := Nat.le_of_succ_le hk
  ((mVec idx.succ / mVec idx.castSucc) * (ζC τ k hk' G' U') ^
    (mVec idx.succ / mVec idx.castSucc - 1)) * (mProd mVec k hk' * s * β * RCh τ 0 k hk' B G' U')

private lemma hasDerivAt_zeta_succ {k : ℕ} (hk : k + 1 ≤ r) {p₀ : ℝ} {S : Set ℝ} (hS : S ∈ 𝓝 p₀)
    (τf : ℝ → ℝ) (Gf : ℝ → Mat m n) (Uf : ℝ → Lev m n r) (Bf : ℝ → CFn m n r)
    (hB₀ : HTEB 0 (Bf p₀)) {C_dom B_dom : ℝ}
    (hdom : ∀ uk, ∀ q' ∈ S, |zetaDerivIntegrand x y p q mVec β s hk (τf q') (Bf q') (Gf q')
      (upd (Uf q') ⟨k, Nat.lt_succ_of_lt hk⟩ uk)| ≤ C_dom * Real.exp (B_dom * levelL1Norm uk))
    (hderiv : ∀ uk, ∀ q' ∈ S, HasDerivAt (fun r' ↦ ζC (τf r') k (Nat.le_of_succ_le hk) (Gf r')
        (upd (Uf r') ⟨k, Nat.lt_succ_of_lt hk⟩ uk))
      (mProd mVec k (Nat.le_of_succ_le hk) * s * β * RCh (τf q') 0 k (Nat.le_of_succ_le hk)
        (Bf q') (Gf q') (upd (Uf q') ⟨k, Nat.lt_succ_of_lt hk⟩ uk)) q') :
    HasDerivAt (fun q' ↦ ζC (τf q') (k + 1) hk (Gf q') (Uf q'))
      (mProd mVec (k + 1) hk * s * β * RCh (τf p₀) 0 (k + 1) hk (Bf p₀) (Gf p₀) (Uf p₀)) p₀ := by
  let hk' : k ≤ r := Nat.le_of_succ_le hk; let idx : Fin (r + 1) := ⟨k, Nat.lt_succ_of_lt hk⟩
  let α : ℝ := mVec idx.succ / mVec idx.castSucc; let Pk : ℝ := mProd mVec k hk'
  let F (q' : ℝ) (uk : LevelSample m n) : ℝ := (ζC (τf q') k hk' (Gf q') (upd (Uf q') idx uk)) ^ α
  let F' (q' : ℝ) (uk : LevelSample m n) : ℝ :=
    zetaDerivIntegrand x y p q mVec β s hk (τf q') (Bf q') (Gf q') (upd (Uf q') idx uk)
  have hH₀ : HTEB k (zetaDerivIntegrand x y p q mVec β s hk (τf p₀) (Bf p₀)) :=
    ((hasTailExpBound_zetaCascade_rpow x y p q mVec β s (τf p₀) k hk' (α - 1)).const_mul α).mul
      ((hB₀.rawChain x y p q mVec β s (τf p₀) (Nat.zero_le k) hk').const_mul (Pk * s * β))
  have hstep := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (s := S) (μ := levelMeasure m n p q idx) (F := F) (F' := F')
    (bound := fun uk ↦ C_dom * Real.exp (B_dom * levelL1Norm uk)) hS
    (Eventually.of_forall fun q' ↦ ((hasTailExpBound_zetaCascade_rpow x y p q mVec β s (τf q')
      k hk' α).continuous_update (Gf q') (Uf q') idx).aestronglyMeasurable)
    ((hasTailExpBound_zetaCascade_rpow x y p q mVec β s (τf p₀) k hk' α).integrable_level_eq
      (rfl : idx.1 = k) p q (Gf p₀) (Uf p₀))
    (hH₀.continuous_update (Gf p₀) (Uf p₀) idx).aestronglyMeasurable
    (ae_of_all _ fun uk q' hq' ↦ by rw [Real.norm_eq_abs]; exact hdom uk q' hq')
    ((integrable_exp_levelL1Norm p q idx B_dom).const_mul C_dom)
    (ae_of_all _ fun uk q' hq' ↦ by
      simpa only [F, F', zetaDerivIntegrand, Function.comp_def] using (Real.hasDerivAt_rpow_const
        (p := α) (Or.inl (zetaCascade_pos x y p q mVec β s (τf q') k hk' _ _).ne')).comp q'
        (hderiv uk q' hq'))).2
  rw [show (fun q' ↦ ζC (τf q') (k + 1) hk (Gf q') (Uf q')) =
      fun q' ↦ ∫ uk, F q' uk ∂levelMeasure m n p q idx from
    funext fun q' ↦ zetaCascade_succ x y p q mVec β s (τf q') k hk (Gf q') (Uf q')]
  have hP : mProd mVec (k + 1) hk = Pk * α := by
    dsimp only [mProd, Pk]; rw [Fin.prod_univ_castSucc]; rfl
  refine hstep.congr_deriv ?_; rw [hP, rawChain_succ_of_le x y p q mVec β s (τf p₀) (Nat.zero_le k)
    hk, rawOp_def, ← integral_const_mul]
  exact integral_congr_ae (ae_of_all _ fun _ ↦ by
    dsimp only [F', zetaDerivIntegrand, idx, α, Pk]; ring)

/-- Directional derivative of `zetaCascade` at level `k ≤ r` along perturbations
`(G + ε • ΔG, U + ε • ΔU)` vanishing on auxiliary levels strictly below `k`. -/
theorem hasDerivAt_zetaCascade_dir (t : ℝ) (k : ℕ) (hk : k ≤ r) (G ΔG : Mat m n)
    (U ΔU : Lev m n r) (hΔU : ∀ idx : Fin (r + 1), idx.1 < k → ΔU idx = 0) (ε₀ : ℝ) :
    HasDerivAt (fun ε : ℝ ↦ ζC t k hk (G + ε • ΔG) (U + ε • ΔU))
      ((∏ v : Fin k, (mVec ⟨v.1 + 1, by omega⟩ / mVec ⟨v.1, by omega⟩)) * s * β *
        RCh t 0 k hk (fun G' U' ↦ ∑ p₁ : I₁, ∑ p₂ : I₂,
          (IP t G' U' p₁) ^ (s - 1) * BW t G' U' p₁ p₂ * BP t ΔG ΔU p₁ p₂)
          (G + ε₀ • ΔG) (U + ε₀ • ΔU)) ε₀ := by
  let F₀ : CFn m n r := fun G' U' ↦ ∑ p₁ : I₁, ∑ p₂ : I₂,
    (IP t G' U' p₁) ^ (s - 1) * BW t G' U' p₁ p₂ * BP t ΔG ΔU p₁ p₂
  have hF₀ : HTEB 0 F₀ := hteb_sum fun p₁ ↦ hteb_sum fun p₂ ↦
    ((hasTailExpBound_innerPartition_rpow x y β t p₁ (s - 1)).mul
      (hasTailExpBound_boltzmannWeight x y β t p₁ p₂)).mul
      (HasTailExpBound.const 0 (BP t ΔG ΔU p₁ p₂))
  induction k generalizing G U ε₀ with
  | zero =>
    exact hasDerivAt_zeta_zero x y p q mVec β s hk (fun _ ↦ t) (G + · • ΔG) (U + · • ΔU)
      (BP t ΔG ΔU) fun p₁ p₂ ↦ hasDerivAt_bilinearProcess_dir x y t G ΔG U ΔU p₁ p₂ ε₀
  | succ k ih =>
    let hk' : k ≤ r := Nat.le_of_succ_le hk; let idx : Fin (r + 1) := ⟨k, Nat.lt_succ_of_lt hk⟩
    have hupd (ε : ℝ) (uk : LevelSample m n) :
        upd (U + ε • ΔU) ⟨k, Nat.lt_succ_of_lt hk⟩ uk =
          upd U ⟨k, Nat.lt_succ_of_lt hk⟩ uk + ε • ΔU := by
      funext j; by_cases hj : j = ⟨k, Nat.lt_succ_of_lt hk⟩
      · subst hj; simp [hΔU ⟨k, Nat.lt_succ_of_lt hk⟩ (Nat.lt_succ_self k)]
      · simp [Function.update_of_ne hj]
    obtain ⟨_, KH, BH, hKH, hBH, hbH⟩ : HTEB k (zetaDerivIntegrand x y p q mVec β s hk t F₀) :=
      ((hasTailExpBound_zetaCascade_rpow x y p q mVec β s t k hk' _).const_mul _).mul
        ((hF₀.rawChain x y p q mVec β s t (Nat.zero_le k) hk').const_mul _)
    let L₀ : ℝ := tailL1Norm (k + 1) (G + ε₀ • ΔG) (U + ε₀ • ΔU) + tailL1Norm (k + 1) ΔG ΔU
    refine hasDerivAt_zeta_succ x y p q mVec β s hk (Metric.closedBall_mem_nhds ε₀ zero_lt_one)
      (fun _ ↦ t) (G + · • ΔG) (U + · • ΔU) (fun _ ↦ F₀) hF₀
      (C_dom := KH * Real.exp (BH * L₀)) (B_dom := BH) (fun uk ε hε ↦ ?_) (fun uk ε _ ↦ ?_)
    · have hε' : |ε - ε₀| ≤ 1 := by simpa [Real.dist_eq] using Metric.mem_closedBall.mp hε
      have hL : tailL1Norm k (G + ε • ΔG) (upd (U + ε • ΔU) idx uk) ≤ L₀ + levelL1Norm uk := by
        rw [tailL1Norm_update_eq (rfl : idx.1 = k),
          show G + ε • ΔG = (G + ε₀ • ΔG) + (ε - ε₀) • ΔG by rw [sub_smul]; abel,
          show U + ε • ΔU = (U + ε₀ • ΔU) + (ε - ε₀) • ΔU by rw [sub_smul]; abel]
        linarith [tailL1Norm_add_smul_le_of_abs_le_one (k + 1) hε'
          (G + ε₀ • ΔG) ΔG (U + ε₀ • ΔU) ΔU]
      exact (hbH _ _).trans <| (mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hL hBH)) hKH).trans_eq
        (by rw [mul_add, Real.exp_add, mul_assoc])
    · simp_rw [hupd]; exact ih hk' G (upd U idx uk) (fun j hj ↦ hΔU j (Nat.lt_succ_of_lt hj)) ε

/-- Directional derivative of `(zetaCascade ... k hk) ^ α` when `ΔU` vanishes below level `k`. -/
theorem hasDerivAt_zetaCascade_rpow_dir (t : ℝ) (k : ℕ) (hk : k ≤ r) (G ΔG : Mat m n)
    (U ΔU : Lev m n r) (hΔU : ∀ idx : Fin (r + 1), idx.1 < k → ΔU idx = 0) (α ε₀ : ℝ) :
    HasDerivAt (fun ε : ℝ ↦ (ζC t k hk (G + ε • ΔG) (U + ε • ΔU)) ^ α)
      (α * (ζC t k hk (G + ε₀ • ΔG) (U + ε₀ • ΔU)) ^ (α - 1) *
        ((∏ v : Fin k, (mVec ⟨v.1 + 1, by omega⟩ / mVec ⟨v.1, by omega⟩)) * s * β *
          RCh t 0 k hk (fun G' U' ↦ ∑ p₁ : I₁, ∑ p₂ : I₂,
            (IP t G' U' p₁) ^ (s - 1) * BW t G' U' p₁ p₂ * BP t ΔG ΔU p₁ p₂)
            (G + ε₀ • ΔG) (U + ε₀ • ΔU))) ε₀ := by
  simpa only [Function.comp_def] using (Real.hasDerivAt_rpow_const (p := α)
    (Or.inl (zetaCascade_pos x y p q mVec β s t k hk _ _).ne')).comp ε₀
    (hasDerivAt_zetaCascade_dir x y p q mVec β s t k hk G ΔG U ΔU hΔU ε₀)

private lemma zeta_rpow_mul_bound_Icc {a b : ℝ} {k : ℕ} (hk : k + 1 ≤ r) {H : ℝ → CFn m n r}
    {Kk Bk : ℝ} (hKk : 0 ≤ Kk) (hBk : 0 ≤ Bk)
    (hbk : ∀ τ ∈ Set.Icc a b, ∀ G U, |H τ G U| ≤ Kk * Real.exp (Bk * tailL1Norm k G U)) :
    let hk' : k ≤ r := Nat.le_of_succ_le hk; let idx : Fin (r + 1) := ⟨k, Nat.lt_succ_of_lt hk⟩
    ∃ C₁ B₁ : ℝ, 0 ≤ C₁ ∧ 0 ≤ B₁ ∧ ∀ τ ∈ Set.Icc a b, ∀ G U uk,
      |(ζC τ k hk' G (upd U idx uk)) ^ (mVec idx.succ / mVec idx.castSucc - 1) *
        H τ G (upd U idx uk)| ≤
        C₁ * Real.exp (B₁ * tailL1Norm (k + 1) G U) * Real.exp (B₁ * levelL1Norm uk) := by
  let hk' : k ≤ r := Nat.le_of_succ_le hk; let idx : Fin (r + 1) := ⟨k, Nat.lt_succ_of_lt hk⟩
  let α : ℝ := mVec idx.succ / mVec idx.castSucc
  obtain ⟨cz, Cz, Bz, hcz, hCz, hBz, hbz⟩ :=
    zetaCascade_exp_bounds_Icc_gen x y p q mVec β s k hk' a b
  let C' : ℝ := max (cz ^ (α - 1)) (Cz ^ (α - 1)); let B₁ : ℝ := |α - 1| * Bz + Bk
  have hC' : 0 ≤ C' := le_max_of_le_left (Real.rpow_pos_of_pos hcz (α - 1)).le
  refine ⟨C' * Kk, B₁, mul_nonneg hC' hKk, add_nonneg (mul_nonneg (abs_nonneg _) hBz) hBk,
    fun τ hτ G U uk ↦ ?_⟩
  rw [abs_mul, abs_of_pos (Real.rpow_pos_of_pos (zetaCascade_pos x y p q mVec β s τ k hk' G _) _)]
  have hz := (rpow_exp_bounds hcz hCz (hbz τ hτ G (upd U idx uk)).1
    (hbz τ hτ G (upd U idx uk)).2 (α - 1)).2
  refine (mul_le_mul hz (hbk τ hτ G (upd U idx uk)) (abs_nonneg _)
    (mul_nonneg hC' (Real.exp_pos _).le)).trans_eq ?_
  rw [mul_exp_mul_mul_exp, mul_assoc (C' * Kk), ← Real.exp_add]; congr 2
  rw [tailL1Norm_update_eq (rfl : idx.1 = k)]; dsimp only [idx, B₁]; ring

private lemma rawChain_timeBase_exp_bound_Icc {a b : ℝ} (ha : 0 < a) (hb : b < 1) :
    ∀ (k : ℕ) (hk : k ≤ r), ∃ K B : ℝ, 0 ≤ K ∧ 0 ≤ B ∧ ∀ τ ∈ Set.Icc a b, ∀ G U,
      |RCh τ 0 k hk (TB τ) G U| ≤ K * Real.exp (B * tailL1Norm k G U) := by
  intro k; induction k with
  | zero =>
    intro hk; obtain ⟨Kd, hKd, hbd⟩ := abs_bilinearProcessTimeDeriv_le_Icc (r := r) x y ha hb
    obtain ⟨_, C₀, B₀, _, hC₀, _, hb₀⟩ := zetaCascade_exp_bounds_Icc_gen x y p q mVec β s 0 hk a b
    refine ⟨C₀ * Kd, B₀ + 1, by positivity, by positivity, fun τ hτ G U ↦ ?_⟩
    rw [rawChain_zero]; dsimp only [timeBase]
    have hZ : (∑ i₁ : I₁, ∑ i₂ : I₂, (IP τ G U i₁) ^ (s - 1) * BW τ G U i₁ i₂) = ζC τ 0 hk G U := by
      rw [zetaCascade_zero, partitionZ_def]; refine Finset.sum_congr rfl fun i₁ _ ↦ ?_
      have hp := (innerPartition_pos x y β τ G U i₁).ne'
      rw [← Finset.mul_sum, ← innerPartition_def, Real.rpow_sub_one hp, div_mul_cancel₀ _ hp]
    have hsum : |∑ i₁ : I₁, ∑ i₂ : I₂, (IP τ G U i₁) ^ (s - 1) * BW τ G U i₁ i₂ * BPT τ G U i₁ i₂| ≤
        ζC τ 0 hk G U * (Kd * Real.exp (tailL1Norm 0 G U)) := by
      rw [← hZ, Finset.sum_mul]; refine (Finset.abs_sum_le_sum_abs _ _).trans
        (Finset.sum_le_sum fun i₁ _ ↦ ?_); rw [Finset.sum_mul]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i₂ _ ↦ ?_)
      have hw := mul_pos (Real.rpow_pos_of_pos (innerPartition_pos x y β τ G U i₁) (s - 1))
        (boltzmannWeight_pos x y β τ G U i₁ i₂)
      rw [abs_mul, abs_of_pos hw]; exact mul_le_mul_of_nonneg_left ((hbd τ hτ G U i₁ i₂).trans
        (mul_le_mul_of_nonneg_left ((le_add_of_nonneg_right zero_le_one).trans
          (Real.add_one_le_exp _)) hKd)) hw.le
    refine (hsum.trans (mul_le_mul (hb₀ τ hτ G U).2 le_rfl (mul_nonneg hKd (Real.exp_pos _).le)
      (mul_nonneg hC₀.le (Real.exp_pos _).le))).trans_eq ?_
    rw [add_mul, one_mul, Real.exp_add]; ring
  | succ k ih =>
    intro hk; obtain ⟨Kk, Bk, hKk, hBk, hbk⟩ := ih (Nat.le_of_succ_le hk)
    obtain ⟨C₁, B₁, hC₁, hB₁, hb₁⟩ := zeta_rpow_mul_bound_Icc x y p q mVec β s hk hKk hBk hbk
    let idx : Fin (r + 1) := ⟨k, Nat.lt_succ_of_lt hk⟩
    let m_hi : ℝ := ∫ uk, Real.exp (B₁ * levelL1Norm uk) ∂levelMeasure m n p q idx
    refine ⟨C₁ * m_hi, B₁, mul_nonneg hC₁ (integral_nonneg fun _ ↦ (Real.exp_pos _).le), hB₁,
      fun τ hτ G U ↦ ?_⟩
    rw [rawChain_succ_of_le x y p q mVec β s τ (Nat.zero_le k) hk, rawOp_def, ← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le ((integrable_exp_levelL1Norm p q idx B₁).const_mul
        (C₁ * Real.exp (B₁ * tailL1Norm (k + 1) G U)))
      (ae_of_all _ fun uk ↦ ?_)).trans_eq (by dsimp only [m_hi]; rw [integral_const_mul]; ring)
    rw [Real.norm_eq_abs]; exact hb₁ τ hτ G U uk

/-- Interior parametric $t$-derivative of `zetaCascade` at level `k ≤ r` for `t ∈ Set.Ioo 0 1`. -/
theorem hasDerivAt_zetaCascade_time {t : ℝ} (ht : t ∈ Set.Ioo 0 1) (k : ℕ) (hk : k ≤ r)
    (G : Mat m n) (U : Lev m n r) :
    HasDerivAt (fun τ : ℝ ↦ ζC τ k hk G U)
      ((∏ v : Fin k, (mVec ⟨v.1 + 1, by omega⟩ / mVec ⟨v.1, by omega⟩)) * s * β *
        RCh t 0 k hk (fun G' U' ↦ ∑ i₁ : I₁, ∑ i₂ : I₂,
          (IP t G' U' i₁) ^ (s - 1) * BW t G' U' i₁ i₂ * BPT t G' U' i₁ i₂) G U) t := by
  induction k generalizing t G U with
  | zero =>
    exact hasDerivAt_zeta_zero x y p q mVec β s hk (fun τ ↦ τ) (fun _ ↦ G) (fun _ ↦ U)
      (BPT t G U) fun i₁ i₂ ↦ hasDerivAt_bilinearProcess_time x y ht G U i₁ i₂
  | succ k ih =>
    let hk' : k ≤ r := Nat.le_of_succ_le hk; let idx : Fin (r + 1) := ⟨k, Nat.lt_succ_of_lt hk⟩
    let α : ℝ := mVec idx.succ / mVec idx.castSucc; let Pk : ℝ := mProd mVec k hk'
    obtain ⟨ha, hb, hs_nhds⟩ := ioo_half_nhds ht
    obtain ⟨Kr, Br, hKr, hBr, hbr⟩ := rawChain_timeBase_exp_bound_Icc x y p q mVec β s ha hb k hk'
    obtain ⟨C₁, B₁, _, _, hb₁⟩ := zeta_rpow_mul_bound_Icc x y p q mVec β s hk hKr hBr hbr
    let C_dom : ℝ := |α * Pk * s * β| * (C₁ * Real.exp (B₁ * tailL1Norm (k + 1) G U))
    refine hasDerivAt_zeta_succ x y p q mVec β s hk hs_nhds (fun τ ↦ τ) (fun _ ↦ G) (fun _ ↦ U)
      TB (hasTailExpBound_timeBase x y β s t) (C_dom := C_dom) (B_dom := B₁)
      (fun uk τ hτ ↦ ?_) (fun uk τ hτ ↦ ih ⟨ha.trans_le hτ.1, hτ.2.trans_lt hb⟩ hk' G _)
    dsimp only [zetaDerivIntegrand]; rw [show ((mVec idx.succ / mVec idx.castSucc) *
        (ζC τ k hk' G (upd U idx uk)) ^ (mVec idx.succ / mVec idx.castSucc - 1)) *
        (Pk * s * β * RCh τ 0 k hk' (TB τ) G (upd U idx uk)) = (α * Pk * s * β) *
        ((ζC τ k hk' G (upd U idx uk)) ^ (mVec idx.succ / mVec idx.castSucc - 1) *
          RCh τ 0 k hk' (TB τ) G (upd U idx uk)) by dsimp only [α]; ring, abs_mul (α * Pk * s * β)]
    exact (mul_le_mul_of_nonneg_left (hb₁ τ hτ G U uk) (abs_nonneg _)).trans_eq
      (by dsimp only [C_dom]; ring)

section ExpectRawDivFixedT
variable (t : ℝ)
private noncomputable def expectRawDiv (F : CFn m n r) : ℝ :=
  expectOuter p q fun G U ↦ RCh t 0 r le_rfl F G U / ζC t r le_rfl G U
local notation "ER" => expectRawDiv x y p q mVec β s t
local notation "ΦCh0" => phiChain x y p q mVec β s t 0 r le_rfl

private lemma expectRawDiv_eq_phi (F : CFn m n r) :
    ER F = expectOuter p q (ΦCh0 (fun G' U' ↦ F G' U' / ζC t 0 (Nat.zero_le r) G' U')) :=
  congrArg (expectOuter p q) <| funext fun G ↦ funext fun U ↦
    rawChain_div_zetaCascade x y p q mVec β s t (Nat.zero_le r) le_rfl F G U
private lemma expectRawDiv_const_mul (c : ℝ) (F : CFn m n r) :
    ER (fun G' U' ↦ c * F G' U') = c * ER F := by
  rw [expectRawDiv_eq_phi, expectRawDiv_eq_phi, expectOuter_def, expectOuter_def,
    ← integral_const_mul]; refine integral_congr_ae (ae_of_all _ fun _ ↦ ?_); dsimp only
  rw [← phiChain_const_mul x y p q mVec β s t 0 r le_rfl c]; congr 1; ext; ring
private lemma expectRawDiv_add {F₁ F₂ : CFn m n r} (h₁ : HTEB 0 F₁) (h₂ : HTEB 0 F₂) :
    ER (fun G' U' ↦ F₁ G' U' + F₂ G' U') = ER F₁ + ER F₂ := by
  have hd {F : CFn m n r} (h : HTEB 0 F) :
      HTEB 0 (fun G' U' ↦ F G' U' / ζC t 0 (Nat.zero_le r) G' U') := by
    convert h.mul (hasTailExpBound_zetaCascade_rpow x y p q mVec β s t 0 (Nat.zero_le r) (-1))
      using 1; ext; rw [div_eq_mul_inv, Real.rpow_neg_one]
  rw [expectRawDiv_eq_phi, expectRawDiv_eq_phi, expectRawDiv_eq_phi, expectOuter_def,
    expectOuter_def, expectOuter_def,
    ← integral_add (((hd h₁).phiChain_zero x y p q mVec β s t 0 r le_rfl).integrable_outer p q)
      (((hd h₂).phiChain_zero x y p q mVec β s t 0 r le_rfl).integrable_outer p q)]
  refine integral_congr_ae (ae_of_all _ fun _ ↦ ?_); dsimp only
  rw [← phiChain_add x y p q mVec β s t 0 r le_rfl (hd h₁) (hd h₂)]; congr 1; ext; exact add_div ..
private lemma expectRawDiv_sub {F₁ F₂ : CFn m n r} (h₁ : HTEB 0 F₁) (h₂ : HTEB 0 F₂) :
    ER (fun G' U' ↦ F₁ G' U' - F₂ G' U') = ER F₁ - ER F₂ := by
  simp_rw [sub_eq_add_neg]; rw [expectRawDiv_add x y p q mVec β s t h₁ h₂.neg,
    show (fun G' U' ↦ -F₂ G' U') = fun G' U' ↦ (-1 : ℝ) * F₂ G' U' from by ext; ring,
    expectRawDiv_const_mul]; ring
private lemma expectRawDiv_finset_sum {ι : Type*} (s' : Finset ι) {F : ι → CFn m n r}
    (hF : ∀ i ∈ s', HTEB 0 (F i)) : ER (fun G' U' ↦ ∑ i ∈ s', F i G' U') = ∑ i ∈ s', ER (F i) := by
  classical induction s' using Finset.induction_on with
  | empty => simpa using expectRawDiv_const_mul x y p q mVec β s t 0 (fun _ _ ↦ 0)
  | @insert i₀ s' hi₀ ih =>
    simp_rw [Finset.sum_insert hi₀]; rw [expectRawDiv_add x y p q mVec β s t
      (hF i₀ (Finset.mem_insert_self i₀ s')) (HasTailExpBound.finset_sum s' fun i hi ↦
        hF i (Finset.mem_insert_of_mem hi)), ih fun i hi ↦ hF i (Finset.mem_insert_of_mem hi)]
private lemma er_sum {ι : Type*} [Fintype ι] {F : ι → CFn m n r} (hF : ∀ i, HTEB 0 (F i)) :
    ER (fun G' U' ↦ ∑ i, F i G' U') = ∑ i, ER (F i) :=
  expectRawDiv_finset_sum x y p q mVec β s t Finset.univ fun i _ ↦ hF i
local notation "ER_sum" => er_sum x y p q mVec β s t
private lemma er_lin3 (a₁ a₂ a₃ : ℝ) {F₁ F₂ F₃ : CFn m n r}
    (h₁ : HTEB 0 F₁) (h₂ : HTEB 0 F₂) (h₃ : HTEB 0 F₃) :
    ER (fun G' U' ↦ a₁ * F₁ G' U' + a₂ * F₂ G' U' - a₃ * F₃ G' U') =
      a₁ * ER F₁ + a₂ * ER F₂ - a₃ * ER F₃ := by
  rw [expectRawDiv_sub x y p q mVec β s t ((h₁.const_mul a₁).add (h₂.const_mul a₂))
      (h₃.const_mul a₃), expectRawDiv_add x y p q mVec β s t (h₁.const_mul a₁) (h₂.const_mul a₂),
    expectRawDiv_const_mul, expectRawDiv_const_mul, expectRawDiv_const_mul]

private lemma expectRawDiv_two_timeBase_eq :
    2 * ER (TB t) = ∑ i₁ : I₁, ∑ i₂ : I₂,
      ((1 / Real.sqrt t) * (∑ j : Fin m, ∑ a : Fin n, termTGEntry x y p q mVec β s t i₁ i₂ j a) -
        ∑ c : Fin (r + 1),
          ((1 / Real.sqrt (1 - t)) * (∑ j : Fin m, termTk1 x y p q mVec β s t c i₁ i₂ j) +
            (1 / Real.sqrt (1 - t)) * (∑ a : Fin n, termTk2 x y p q mVec β s t c i₁ i₂ a) -
            (1 / Real.sqrt t) * termTk3 x y p q mVec β s t c i₁ i₂)) := by
  rw [← expectRawDiv_const_mul, show (fun G' U' ↦ 2 * TB t G' U') = fun G' U' ↦
    ∑ i₁ : I₁, ∑ i₂ : I₂, 2 * ((IP t G' U' i₁) ^ (s - 1) * BW t G' U' i₁ i₂ * BPT t G' U' i₁ i₂)
    from funext fun _ ↦ funext fun _ ↦ by simp only [timeBase, Finset.mul_sum],
    ER_sum fun i₁ ↦ hteb_sum fun i₂ ↦ (hasTailExpBound_timeBaseTerm x y β s t i₁ i₂).const_mul 2]
  refine Finset.sum_congr rfl fun i₁ _ ↦ ?_
  rw [ER_sum fun i₂ ↦ (hasTailExpBound_timeBaseTerm x y β s t i₁ i₂).const_mul 2]
  refine Finset.sum_congr rfl fun i₂ _ ↦ ?_
  let W : CFn m n r := fun G' U' ↦ (IP t G' U' i₁) ^ (s - 1) * BW t G' U' i₁ i₂
  have hW := (hasTailExpBound_innerPartition_rpow (r := r) x y β t i₁ (s - 1)).mul
    (hasTailExpBound_boltzmannWeight x y β t i₁ i₂)
  have hTG (j : Fin m) (a : Fin n) :=
    hW.mul ((hasTailExpBound_matrixEntry j a).const_mul ((y i₂).ofLp j * (x i₁).ofLp a))
  have hk1 (c : Fin (r + 1)) (j : Fin m) :=
    hW.mul ((hasTailExpBound_levelU2 c j).const_mul (‖x i₁‖ * (y i₂).ofLp j))
  have hk2 (c : Fin (r + 1)) (a : Fin n) :=
    hW.mul ((hasTailExpBound_levelH c a).const_mul (‖y i₂‖ * (x i₁).ofLp a))
  have hk3 (c : Fin (r + 1)) := hW.mul ((hasTailExpBound_levelFst c).const_mul (‖x i₁‖ * ‖y i₂‖))
  have htg := hteb_sum fun j ↦ hteb_sum fun a ↦ hTG j a
  have hu1 (c : Fin (r + 1)) := hteb_sum fun j ↦ hk1 c j
  have hu2 (c : Fin (r + 1)) := hteb_sum fun a ↦ hk2 c a
  have hBc (c : Fin (r + 1)) := (((hu1 c).const_mul (1 / Real.sqrt (1 - t))).add
    ((hu2 c).const_mul (1 / Real.sqrt (1 - t)))).sub ((hk3 c).const_mul (1 / Real.sqrt t))
  have hpt : (fun G' U' ↦ 2 * (W G' U' * BPT t G' U' i₁ i₂)) = fun G' U' ↦
      (1 / Real.sqrt t) * (∑ j, ∑ a, W G' U' * ((y i₂).ofLp j * (x i₁).ofLp a * G' j a)) -
      ∑ c, ((1 / Real.sqrt (1 - t)) * (∑ j, W G' U' * (‖x i₁‖ * (y i₂).ofLp j * (U' c).2.1.ofLp j))
        + (1 / Real.sqrt (1 - t)) * (∑ a, W G' U' * (‖y i₂‖ * (x i₁).ofLp a * (U' c).2.2.ofLp a))
        - (1 / Real.sqrt t) * (W G' U' * (‖x i₁‖ * ‖y i₂‖ * (U' c).1))) := by
    ext G' U'; let w : ℝ := W G' U'; change 2 * (w * BPT t G' U' i₁ i₂) = _
    have heq4 : ⟪∑ c : Fin (r + 1), (U' c).2.2, x i₁⟫_ℝ =
        ∑ c : Fin (r + 1), ∑ a : Fin n, (x i₁).ofLp a * (U' c).2.2.ofLp a := by
      rw [sum_inner]; exact Finset.sum_congr rfl fun _ _ ↦ by
        rw [real_inner_comm, inner_euclidean_eq_sum]
    rw [bilinearProcessTimeDeriv_def, inner_toEuclideanLin_eq_sum, inner_sum, heq4]
    simp_rw [inner_euclidean_eq_sum,
      show ∀ j a, W G' U' * ((y i₂).ofLp j * (x i₁).ofLp a * G' j a) =
        w * ((y i₂).ofLp j * G' j a * (x i₁).ofLp a) from fun _ _ ↦ by dsimp only [w]; ring,
      show ∀ c j, W G' U' * (‖x i₁‖ * (y i₂).ofLp j * (U' c).2.1.ofLp j) =
        (w * ‖x i₁‖) * ((y i₂).ofLp j * (U' c).2.1.ofLp j) from fun _ _ ↦ by dsimp only [w]; ring,
      show ∀ c a, W G' U' * (‖y i₂‖ * (x i₁).ofLp a * (U' c).2.2.ofLp a) =
        (w * ‖y i₂‖) * ((x i₁).ofLp a * (U' c).2.2.ofLp a) from fun _ _ ↦ by dsimp only [w]; ring,
      show ∀ c, W G' U' * (‖x i₁‖ * ‖y i₂‖ * (U' c).1) =
        (w * ‖x i₁‖ * ‖y i₂‖) * (U' c).1 from fun _ ↦ by dsimp only [w]; ring,
      Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]; ring
  change ER (fun G' U' ↦ 2 * (W G' U' * BPT t G' U' i₁ i₂)) = _
  rw [hpt, expectRawDiv_sub x y p q mVec β s t (htg.const_mul _) (hteb_sum hBc),
    expectRawDiv_const_mul, ER_sum fun j ↦ hteb_sum (hTG j), ER_sum hBc]
  congr 1
  · congr 1; exact Finset.sum_congr rfl fun j _ ↦ ER_sum (hTG j)
  · refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [er_lin3 x y p q mVec β s t _ _ _ (hu1 c) (hu2 c) (hk3 c), ER_sum (hk1 c), ER_sum (hk2 c)]
    rfl
end ExpectRawDivFixedT

private lemma hasTailExpBound_log_zeta (τ : ℝ) :
    HTEB r (fun G U ↦ Real.log (ζC τ r le_rfl G U)) := by
  obtain ⟨c, C, B, hc, hC, hB, hb⟩ := zetaCascade_exp_bounds x y p q mVec β s τ r le_rfl
  let K : ℝ := max |Real.log c| |Real.log C| + B
  refine ⟨((continuous_zetaCascade x y p q mVec β s r le_rfl).comp
      (continuous_const.prodMk continuous_id)).log
      fun _ ↦ (zetaCascade_pos x y p q mVec β s τ r le_rfl _ _).ne',
    K, 1, add_nonneg (le_max_of_le_left (abs_nonneg _)) hB, zero_le_one, fun G U ↦ ?_⟩
  let L := tailL1Norm r G U; have hL : 0 ≤ L := tailL1Norm_nonneg r G U
  have hlo := Real.log_le_log (mul_pos hc (Real.exp_pos _)) (hb G U).1
  have hhi := Real.log_le_log (zetaCascade_pos x y p q mVec β s τ r le_rfl G U) (hb G U).2
  rw [Real.log_mul hc.ne' (Real.exp_pos _).ne', Real.log_exp] at hlo
  rw [Real.log_mul hC.ne' (Real.exp_pos _).ne', Real.log_exp] at hhi
  have habs : |Real.log (ζC τ r le_rfl G U)| ≤ max |Real.log c| |Real.log C| + B * L :=
    abs_le.mpr ⟨by linarith [(abs_le.mp (le_max_left |Real.log c| |Real.log C|)).1],
      by linarith [(abs_le.mp (le_max_right |Real.log c| |Real.log C|)).2]⟩
  rw [one_mul]; refine habs.trans ?_; dsimp only [K]; rw [add_mul]
  exact add_le_add (le_mul_of_one_le_right (le_max_of_le_left (abs_nonneg _)) (Real.one_le_exp hL))
    (mul_le_mul_of_nonneg_left ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp L))
      hB)

/-- Interior $t$-derivative decomposition of `psiInterp` on `Set.Ioo 0 1` into `termTGEntry`,
`termTk1`, `termTk2`, and `termTk3`. -/
theorem hasDerivAt_psiInterp_decomp {t : ℝ} (hn : 0 < n) (hβ : 0 < β) (hs : s ≠ 0)
    (hm0 : mVec 0 = 1) (hm_ne : ∀ j : Fin (r + 1), mVec j.castSucc ≠ 0) (ht : t ∈ Set.Ioo 0 1) :
    HasDerivAt (psiInterp x y p q mVec β s)
      ((Real.sign s / (2 * Real.sqrt (n : ℝ))) * ∑ i₁ : I₁, ∑ i₂ : I₂,
        ((1 / Real.sqrt t) * (∑ j : Fin m, ∑ a : Fin n, termTGEntry x y p q mVec β s t i₁ i₂ j a) -
          ∑ c : Fin (r + 1),
            ((1 / Real.sqrt (1 - t)) * (∑ j : Fin m, termTk1 x y p q mVec β s t c i₁ i₂ j) +
              (1 / Real.sqrt (1 - t)) * (∑ a : Fin n, termTk2 x y p q mVec β s t c i₁ i₂ a) -
              (1 / Real.sqrt t) * termTk3 x y p q mVec β s t c i₁ i₂))) t := by
  let mrIdx : Fin (r + 2) := ⟨r, Nat.lt_add_of_pos_right zero_lt_two⟩
  have hmr : mVec mrIdx ≠ 0 := by
    rw [show mrIdx = (Fin.last r).castSucc from Fin.ext (by simp [mrIdx])]; exact hm_ne (Fin.last r)
  have hsqrtn : Real.sqrt (n : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)).ne'
  have habs_s : |s| ≠ 0 := abs_ne_zero.mpr hs
  let c_psi : ℝ := 1 / (β * |s| * Real.sqrt (n : ℝ) * mVec mrIdx)
  have hPr : mProd mVec r le_rfl = mVec mrIdx := by
    rw [mProd, prod_ratio_mVec mVec hm_ne r (Nat.le_succ r), hm0, div_one]
  obtain ⟨ha, hb, hs_nhds⟩ := ioo_half_nhds ht
  let μ_out := (matrixStdGaussian m n).prod (levelMeasure m n p q (Fin.last r))
  let F_psi (τ : ℝ) (ω : Mat m n × LevelSample m n) : ℝ :=
    c_psi * Real.log (ζC τ r le_rfl ω.1 (upd 0 (Fin.last r) ω.2))
  let F_psi' (τ : ℝ) (ω : Mat m n × LevelSample m n) : ℝ := (Real.sign s / Real.sqrt (n : ℝ)) *
    (RCh τ 0 r le_rfl (TB τ) ω.1 (upd 0 (Fin.last r) ω.2) /
      ζC τ r le_rfl ω.1 (upd 0 (Fin.last r) ω.2))
  have hFpsi'_t : HTEB r (fun G U ↦ (Real.sign s / Real.sqrt (n : ℝ)) *
      (RCh t 0 r le_rfl (TB t) G U / ζC t r le_rfl G U)) := by
    convert (((hasTailExpBound_timeBase x y β s t).rawChain x y p q mVec β s t
        (Nat.zero_le r) le_rfl).mul
        (hasTailExpBound_zetaCascade_rpow x y p q mVec β s t r le_rfl (-1))).const_mul
        (Real.sign s / Real.sqrt (n : ℝ)) using 1
    ext; simp only [div_eq_mul_inv, Real.rpow_neg_one]
  obtain ⟨cz, _, Bz, hcz, _, _, hbz⟩ :=
    zetaCascade_exp_bounds_Icc_gen x y p q mVec β s r le_rfl (t / 2) ((1 + t) / 2)
  obtain ⟨Kr, Br, hKr, _, hbr⟩ := rawChain_timeBase_exp_bound_Icc x y p q mVec β s ha hb r le_rfl
  let B_dom : ℝ := Br + Bz; let C_dom : ℝ := |Real.sign s / Real.sqrt (n : ℝ)| * (Kr * cz⁻¹)
  have hstep := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (s := Set.Icc (t / 2) ((1 + t) / 2)) (μ := μ_out) (F := F_psi) (F' := F_psi')
    (bound := fun ω ↦ C_dom * Real.exp (B_dom * tailL1Norm r ω.1 (upd 0 (Fin.last r) ω.2))) hs_nhds
    (Eventually.of_forall fun τ ↦ (((hasTailExpBound_log_zeta x y p q mVec β s τ).const_mul
      c_psi).integrable_outer p q).aestronglyMeasurable)
    (((hasTailExpBound_log_zeta x y p q mVec β s t).const_mul c_psi).integrable_outer p q)
    (hFpsi'_t.integrable_outer p q).aestronglyMeasurable (ae_of_all _ fun ω τ hτ ↦ ?_)
    ((integrable_exp_tailL1Norm_outer p q r B_dom).const_mul C_dom)
    (ae_of_all _ fun ω τ hτ ↦ ?_)).2
  · rw [show psiInterp x y p q mVec β s = fun τ ↦ ∫ ω, F_psi τ ω ∂μ_out from
      funext fun τ ↦ by rw [psiInterp_def, expectOuter_def]]
    refine hstep.congr_deriv ?_
    have hpull : (∫ ω, F_psi' t ω ∂μ_out) = (Real.sign s / (2 * Real.sqrt (n : ℝ))) *
        (2 * expectRawDiv x y p q mVec β s t (TB t)) := by
      dsimp only [F_psi', expectRawDiv, expectOuter_def, μ_out]; rw [integral_const_mul]; ring
    rw [hpull, expectRawDiv_two_timeBase_eq]
  · dsimp only [F_psi']; let U₀ := upd (0 : Lev m n r) (Fin.last r) ω.2
    let rc := RCh τ 0 r le_rfl (TB τ) ω.1 U₀; let zr := ζC τ r le_rfl ω.1 U₀
    have hzr : 0 < zr := zetaCascade_pos x y p q mVec β s τ r le_rfl ω.1 U₀
    rw [Real.norm_eq_abs, abs_mul (Real.sign s / Real.sqrt (n : ℝ)), abs_div rc, abs_of_pos hzr,
      div_eq_mul_inv |rc|]
    have hinv : zr⁻¹ ≤ cz⁻¹ * Real.exp (Bz * tailL1Norm r ω.1 U₀) := by
      have h1 := inv_anti₀ (mul_pos hcz (Real.exp_pos _)) (hbz τ hτ ω.1 U₀).1
      rwa [mul_inv, ← Real.exp_neg, neg_mul, neg_neg] at h1
    refine (mul_le_mul_of_nonneg_left (mul_le_mul (hbr τ hτ ω.1 U₀) hinv
      (inv_nonneg.mpr hzr.le) (mul_nonneg hKr (Real.exp_pos _).le)) (abs_nonneg _)).trans_eq ?_
    dsimp only [C_dom, B_dom, U₀]; rw [add_mul, Real.exp_add]; ring
  · have hτ_ioo : τ ∈ Set.Ioo 0 1 := ⟨ha.trans_le hτ.1, hτ.2.trans_lt hb⟩
    let U₀ := upd (0 : Lev m n r) (Fin.last r) ω.2
    have hz_ne := (zetaCascade_pos x y p q mVec β s τ r le_rfl ω.1 U₀).ne'
    have hd_z := hasDerivAt_zetaCascade_time x y p q mVec β s hτ_ioo r le_rfl ω.1 U₀
    have hd_log : HasDerivAt (fun τ' ↦ F_psi τ' ω) (c_psi * ((ζC τ r le_rfl ω.1 U₀)⁻¹ *
        (mProd mVec r le_rfl * s * β * RCh τ 0 r le_rfl (TB τ) ω.1 U₀))) τ := by
      simpa only [F_psi, Function.comp_def, mProd] using
        ((Real.hasDerivAt_log hz_ne).comp τ hd_z).const_mul c_psi
    refine hd_log.congr_deriv ?_; dsimp only [F_psi', c_psi, U₀]; rw [hPr, ← div_abs_eq_sign hs]
    have hβ_ne : β ≠ 0 := hβ.ne'; field_simp [hβ_ne, habs_s, hsqrtn, hmr, hz_ne]
end NonemptyCascade

end Papers.arxiv_2311_18092
