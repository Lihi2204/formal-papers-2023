module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luke Marris, Ian Gemp, Georgios Piliouras,
   "Equilibrium-Invariant Embedding, Metric Space, and Fundamental Set of $2\times2$ Normal-Form
   Games", arXiv:2304.09978 (v1), https://arxiv.org/abs/2304.09978. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Geometry.Euclidean.AnnularSector
public import PaperLib.Optimization.GameTheory.PotentialGame
public import PaperLib.Optimization.GameTheory.SymmetricGame
public import Mathlib.Algebra.Order.ToIntervalMod
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Papers.arxiv_2304_09978.AffineEmbedding

import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Tactic.FinCases

/-!
# Two-Parameter Equilibrium-Invariant and Symmetric Embeddings of $2\times 2$ Games

Formalizes the $(\theta_1, \theta_2)$ equilibrium-invariant parameterization of nontrivial
$2\times 2$ games, invariant-zero-sum and common-payoff quadrants, circular $L_p$ metric and
opposite game, $D_4$ symmetry reduction with factor-of-8 area reduction, $(\phi_{\mathrm{coord}},
\phi_{\mathrm{cycle}})$ basis, and symmetric metric from Sections 4 and 5 of `arXiv:2304.09978v1`.

## Main declarations

- `Papers.«arxiv-2304.09978».Game2x2`, `Papers.«arxiv-2304.09978».equil2x2`,
  `Papers.«arxiv-2304.09978».equilEmbed_eq_equil2x2`: $2\times 2$ angle embedding and invariance.
- `Papers.«arxiv-2304.09978».IsInvariantZeroSum`,
  `Papers.«arxiv-2304.09978».IsInvariantCommonPayoff`,
  `Papers.«arxiv-2304.09978».isInvariantCommonPayoff_2x2_iff_weightedPotential`: quadrants.
- `Papers.«arxiv-2304.09978».circleDist`, `Papers.«arxiv-2304.09978».dist2x2`,
  `Papers.«arxiv-2304.09978».dist2x2_eq_max_iff_oppositeAngle`: circular metric and opposite game.
- `Papers.«arxiv-2304.09978».symGroup2x2`, `Papers.«arxiv-2304.09978».symReduce2x2`,
  `Papers.«arxiv-2304.09978».volume_symTriangle2x2`, `Papers.«arxiv-2304.09978».thetaPhiEquiv`,
  `Papers.«arxiv-2304.09978».symDist2x2`: $D_4$ reduction, area, $\Phi$ basis, symmetric metric.

## Source correspondence

Anchored to `main.tex` (`arXiv:2304.09978v1`):
- `\label{thm:equilibrium_invariant_embedding}`: `theta1`, `theta2`, `equil2x2`,
  `equilEmbed_eq_equil2x2`.
- `\label{sec:pseudo_quadrants}`: `IsInvariantZeroSum`, `IsInvariantCommonPayoff`.
- `\label{eq:2x2_distance_metric}`: `circleDist`, `dist2x2`, `oppositeAngle`.
- `\label{thm:equilibrium_symmetric_embedding}`, `\label{alg:equilibrium_symmetric_embedding}`:
  `symGroup2x2`, `symReduce2x2`, `volume_symTriangle2x2`, `thetaPhiEquiv`, `symDist2x2`.
-/

@[expose] public section

namespace Papers.arxiv_2304_09978
open Convexity GameTheory MeasureTheory
open Set (Icc Ico Ioc InjOn univ)
open Real (pi sin cos sqrt arctan2 arccos sin_add cos_add sin_pi_div_four cos_pi_div_four)

/-- Canonical two-player binary-action normal-form game carrier `Fin 2 → (Fin 2 → Fin 2) → ℝ`. -/
abbrev Game2x2 : Type := Fin 2 → (Fin 2 → Fin 2) → ℝ
/-- Joint action profile `(i, j)` in a $2\times 2$ game. -/
def mkProfile2x2 (i j : Fin 2) : Fin 2 → Fin 2 := ![i, j]
@[simp, grind =] theorem mkProfile2x2_zero (i j : Fin 2) : mkProfile2x2 i j 0 = i := rfl
@[simp, grind =] theorem mkProfile2x2_one (i j : Fin 2) : mkProfile2x2 i j 1 = j := rfl
private theorem fin2_cases (k : Fin 2) : k = 0 ∨ k = 1 := by fin_cases k <;> simp
private theorem mkProfile2x2_eta (a : Fin 2 → Fin 2) : mkProfile2x2 (a 0) (a 1) = a := by
  ext k; fin_cases k <;> rfl
private theorem update_zero_mkProfile2x2 (a : Fin 2 → Fin 2) (x : Fin 2) :
    Function.update a 0 x = mkProfile2x2 x (a 1) := by ext k; fin_cases k <;> rfl
private theorem update_one_mkProfile2x2 (a : Fin 2 → Fin 2) (x : Fin 2) :
    Function.update a 1 x = mkProfile2x2 (a 0) x := by ext k; fin_cases k <;> rfl
private theorem sum_profiles2x2 (f : (Fin 2 → Fin 2) → ℝ) : (∑ a, f a) =
    f (mkProfile2x2 0 0) + f (mkProfile2x2 0 1) + f (mkProfile2x2 1 0) + f (mkProfile2x2 1 1) := by
  rw [← (Equiv.mk (fun p : Fin 2 × Fin 2 ↦ mkProfile2x2 p.1 p.2) (fun a ↦ (a 0, a 1))
    (fun _ ↦ rfl) mkProfile2x2_eta).sum_comp, Fintype.sum_prod_type]
  simp only [Fin.sum_univ_two]; exact (add_assoc _ _ _).symm
/-- Construct a `Game2x2` from the $2\times 2$ payoff matrices `M₁, M₂` of players `0` and `1`. -/
def ofMatrices2x2 (M₁ M₂ : Matrix (Fin 2) (Fin 2) ℝ) : Game2x2 :=
  fun p a ↦ if p = 0 then M₁ (a 0) (a 1) else M₂ (a 0) (a 1)
@[simp, grind =] theorem ofMatrices2x2_zero (M₁ M₂ : Matrix (Fin 2) (Fin 2) ℝ)
    (a : Fin 2 → Fin 2) : ofMatrices2x2 M₁ M₂ 0 a = M₁ (a 0) (a 1) := rfl
@[simp, grind =] theorem ofMatrices2x2_one (M₁ M₂ : Matrix (Fin 2) (Fin 2) ℝ)
    (a : Fin 2 → Fin 2) : ofMatrices2x2 M₁ M₂ 1 a = M₂ (a 0) (a 1) := rfl
/-- Player 1's payoff difference $g_1^{AA} - g_1^{BA}$ against opponent action `0`. -/
def diff1A (G : Game2x2) : ℝ := G 0 (mkProfile2x2 0 0) - G 0 (mkProfile2x2 1 0)
/-- Player 1's payoff difference $g_1^{AB} - g_1^{BB}$ against opponent action `1`. -/
def diff1B (G : Game2x2) : ℝ := G 0 (mkProfile2x2 0 1) - G 0 (mkProfile2x2 1 1)
/-- Player 2's payoff difference $g_2^{AA} - g_2^{AB}$ against opponent action `0`. -/
def diff2A (G : Game2x2) : ℝ := G 1 (mkProfile2x2 0 0) - G 1 (mkProfile2x2 0 1)
/-- Player 2's payoff difference $g_2^{BA} - g_2^{BB}$ against opponent action `1`. -/
def diff2B (G : Game2x2) : ℝ := G 1 (mkProfile2x2 1 0) - G 1 (mkProfile2x2 1 1)
/-- Player `0` has nontrivial payoff in a $2\times 2$ game iff `diff1A G ≠ 0` or `diff1B G ≠ 0`. -/
theorem isNontrivialPayoff_zero_iff (G : Game2x2) :
    IsNontrivialPayoff G 0 ↔ diff1A G ≠ 0 ∨ diff1B G ≠ 0 := by
  rw [isNontrivialPayoff_iff, isTrivialPayoff_iff_forall_update, ← not_and_or]; apply not_congr
  simp only [update_zero_mkProfile2x2, diff1A, diff1B, sub_eq_zero]
  refine ⟨fun h ↦ ⟨h (mkProfile2x2 0 0) 0 1, h (mkProfile2x2 0 1) 0 1⟩, fun ⟨hA, hB⟩ a x y ↦ ?_⟩
  generalize a 1 = j; (rcases fin2_cases x with rfl | rfl) <;>
    (rcases fin2_cases y with rfl | rfl) <;> (rcases fin2_cases j with rfl | rfl) <;> linarith
/-- Player `1` has nontrivial payoff in a $2\times 2$ game iff `diff2A G ≠ 0` or `diff2B G ≠ 0`. -/
theorem isNontrivialPayoff_one_iff (G : Game2x2) :
    IsNontrivialPayoff G 1 ↔ diff2A G ≠ 0 ∨ diff2B G ≠ 0 := by
  rw [isNontrivialPayoff_iff, isTrivialPayoff_iff_forall_update, ← not_and_or]; apply not_congr
  simp only [update_one_mkProfile2x2, diff2A, diff2B, sub_eq_zero]
  refine ⟨fun h ↦ ⟨h (mkProfile2x2 0 0) 0 1, h (mkProfile2x2 1 0) 0 1⟩, fun ⟨hA, hB⟩ a x y ↦ ?_⟩
  generalize a 0 = i; (rcases fin2_cases x with rfl | rfl) <;>
    (rcases fin2_cases y with rfl | rfl) <;> (rcases fin2_cases i with rfl | rfl) <;> linarith

/-- Player 1's angle $\theta_1 = \mathrm{arctan2}(\Delta_{1A}, \Delta_{1B}) - \pi / 4$. -/
noncomputable def theta1 (G : Game2x2) : ℝ := arctan2 (diff1A G) (diff1B G) - pi / 4
/-- Player 2's angle $\theta_2 = \mathrm{arctan2}(\Delta_{2A}, \Delta_{2B}) - \pi / 4$. -/
noncomputable def theta2 (G : Game2x2) : ℝ := arctan2 (diff2A G) (diff2B G) - pi / 4
/-- Player 1's canonical zero-mean unit-Frobenius-norm $2\times 2$ payoff matrix at angle `θ₁`. -/
noncomputable def equil2x2Player1 (θ₁ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![sin (θ₁ + pi / 4) / sqrt 2, cos (θ₁ + pi / 4) / sqrt 2],
    ![-sin (θ₁ + pi / 4) / sqrt 2, -cos (θ₁ + pi / 4) / sqrt 2]]
/-- Player 2's canonical zero-mean unit-Frobenius-norm $2\times 2$ payoff matrix at angle `θ₂`. -/
noncomputable def equil2x2Player2 (θ₂ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![sin (θ₂ + pi / 4) / sqrt 2, -sin (θ₂ + pi / 4) / sqrt 2],
    ![cos (θ₂ + pi / 4) / sqrt 2, -cos (θ₂ + pi / 4) / sqrt 2]]
/-- Canonical $2\times 2$ equilibrium-invariant game parameterized by $(\theta_1, \theta_2)$. -/
noncomputable def equil2x2 (θ₁ θ₂ : ℝ) : Game2x2 :=
  ofMatrices2x2 (equil2x2Player1 θ₁) (equil2x2Player2 θ₂)
private theorem equil2x2_one_eq_zero_swap (θ₁ θ₂ : ℝ) (i j : Fin 2) :
    equil2x2 θ₁ θ₂ 1 (mkProfile2x2 i j) = equil2x2 θ₂ θ₁ 0 (mkProfile2x2 j i) := by
  fin_cases i <;> fin_cases j <;> rfl
private noncomputable def equil2x2Nontrivial (θ₁ θ₂ : ℝ) :
    NontrivialEquilGame (Fin 2) (fun _ ↦ Fin 2) :=
  have hz (u v : ℝ) : frobNorm (equil2x2 u v 0) = 1 := by
    rw [frobNorm_apply, sum_profiles2x2, ← Real.sqrt_one]; congr 1
    simp only [equil2x2, ofMatrices2x2_zero, mkProfile2x2_zero, mkProfile2x2_one, equil2x2Player1,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, div_pow, neg_sq,
      Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 2)]; linarith [Real.sin_sq_add_cos_sq (u + pi / 4)]
  have hf : ∀ p, frobNorm (equil2x2 θ₁ θ₂ p) = 1
    | 0 => hz θ₁ θ₂
    | 1 => by rw [← hz θ₂ θ₁, frobNorm_apply, frobNorm_apply, sum_profiles2x2, sum_profiles2x2]
              simp only [equil2x2_one_eq_zero_swap]; ring_nf
  NontrivialEquilGame.mk (equil2x2 θ₁ θ₂) 0 (fun p a ↦ by
    rw [playerMean_apply, Fintype.card_fin, Nat.cast_ofNat, Fin.sum_univ_two, ← mkProfile2x2_eta a]
    generalize a 0 = i, a 1 = j; (fin_cases p <;> fin_cases i <;> fin_cases j) <;>
      simp [equil2x2, equil2x2Player1, equil2x2Player2, Function.update] <;> ring) hf
/-- Every `equil2x2 θ₁ θ₂` has nontrivial payoffs for both players. -/
theorem isNontrivialPayoff_equil2x2 (θ₁ θ₂ : ℝ) (p : Fin 2) :
    IsNontrivialPayoff (equil2x2 θ₁ θ₂) p := (equil2x2Nontrivial θ₁ θ₂).isNontrivialPayoff p
/-- `equil2x2 θ₁ θ₂` is a fixed point of `equilEmbed`. -/
@[simp] theorem equilEmbed_equil2x2 (θ₁ θ₂ : ℝ) :
    equilEmbed (equil2x2 θ₁ θ₂) = equil2x2 θ₁ θ₂ := (equil2x2Nontrivial θ₁ θ₂).equilEmbed_payoff
/-- Nontrivial $2\times 2$ games embed via `equilEmbed G = equil2x2 (theta1 G) (theta2 G)`. -/
theorem equilEmbed_eq_equil2x2 {G : Game2x2} (h₀ : IsNontrivialPayoff G 0)
    (h₁ : IsNontrivialPayoff G 1) : equilEmbed G = equil2x2 (theta1 G) (theta2 G) := by
  have hpos {y x : ℝ} (h : y ≠ 0 ∨ x ≠ 0) : 0 < sqrt (x ^ 2 + y ^ 2) / sqrt 2 :=
    div_pos (Real.sqrt_pos.mpr (by rcases h with h | h <;> positivity)) (by positivity)
  let s : Fin 2 → ℝ := ![sqrt (diff1B G ^ 2 + diff1A G ^ 2) / sqrt 2,
    sqrt (diff2B G ^ 2 + diff2A G ^ 2) / sqrt 2]
  let g (p i j : Fin 2) : ℝ := G p (mkProfile2x2 i j)
  let b : ∀ p : Fin 2, (∀ j : {j // j ≠ p}, Fin 2) → ℝ
    | 0, r => (g 0 0 (r ⟨1, by decide⟩) + g 0 1 (r ⟨1, by decide⟩)) / 2
    | 1, r => (g 1 (r ⟨0, by decide⟩) 0 + g 1 (r ⟨0, by decide⟩) 1) / 2
  have hG : G = affineTransform (equil2x2 (theta1 G) (theta2 G)) s b := by
    ext p a; rw [← mkProfile2x2_eta a]; generalize a 0 = i, a 1 = j
    (fin_cases p <;> fin_cases i <;> fin_cases j) <;>
      simp only [Fin.zero_eta, Fin.mk_one, affineTransform_apply, equil2x2, ofMatrices2x2_zero,
        ofMatrices2x2_one, equil2x2Player1, equil2x2Player2, theta1, theta2, sub_add_cancel,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, s, b, g, restrictOther_apply,
        mkProfile2x2_zero, mkProfile2x2_one, neg_div, mul_neg, div_mul_div_comm,
        Real.mul_self_sqrt (by positivity : (0 : ℝ) ≤ 2), Real.norm_mul_sin_arctan2,
        Real.norm_mul_cos_arctan2, diff1A, diff1B, diff2A, diff2B] <;> ring
  have hs : ∀ p, 0 < s p := fun | 0 => hpos ((isNontrivialPayoff_zero_iff G).mp h₀)
                                | 1 => hpos ((isNontrivialPayoff_one_iff G).mp h₁)
  conv_lhs => rw [hG]
  exact (equilEmbed_affineTransform (A := fun _ ↦ Fin 2) b hs).trans (equilEmbed_equil2x2 _ _)

section Equil2x2Invariance
variable {G : Game2x2} (h₀ : IsNontrivialPayoff G 0) (h₁ : IsNontrivialPayoff G 1)
variable (σ : StdSimplex ℝ (Fin 2 → Fin 2)) (μ : Fin 2 → StdSimplex ℝ (Fin 2)) (ε : Fin 2 → ℝ)
include h₀ h₁
/-- `equil2x2 (theta1 G) (theta2 G)` preserves $\varepsilon$-WSCE with `equilEps G ε`. -/
theorem isEpsWSCE_equil2x2_iff : IsEpsWSCE (equil2x2 (theta1 G) (theta2 G)) σ
    (fun p _ ↦ equilEps G ε p) ↔ IsEpsWSCE G σ (fun p _ ↦ ε p) :=
  equilEmbed_eq_equil2x2 h₀ h₁ ▸ isEpsWSCE_equilEmbed_iff G σ ε
/-- `equil2x2 (theta1 G) (theta2 G)` preserves $\varepsilon$-CE with `equilEps G ε`. -/
theorem isEpsCE_equil2x2_iff : IsEpsCE (equil2x2 (theta1 G) (theta2 G)) σ
    (fun p _ ↦ equilEps G ε p) ↔ IsEpsCE G σ (fun p _ ↦ ε p) :=
  equilEmbed_eq_equil2x2 h₀ h₁ ▸ isEpsCE_equilEmbed_iff G σ ε
/-- `equil2x2 (theta1 G) (theta2 G)` preserves $\varepsilon$-CCE with `equilEps G ε`. -/
theorem isEpsCCE_equil2x2_iff : IsEpsCCE (equil2x2 (theta1 G) (theta2 G)) σ (equilEps G ε) ↔
    IsEpsCCE G σ ε := equilEmbed_eq_equil2x2 h₀ h₁ ▸ isEpsCCE_equilEmbed_iff G σ ε
/-- `equil2x2 (theta1 G) (theta2 G)` preserves $\varepsilon$-NE with `equilEps G ε`. -/
theorem isEpsNE_equil2x2_iff : IsEpsNE (equil2x2 (theta1 G) (theta2 G)) μ
    (fun p _ ↦ equilEps G ε p) ↔ IsEpsNE G μ (fun p _ ↦ ε p) :=
  equilEmbed_eq_equil2x2 h₀ h₁ ▸ isEpsNE_equilEmbed_iff G μ ε
/-- `equil2x2 (theta1 G) (theta2 G)` preserves $\varepsilon$-WSNE with `equilEps G ε`. -/
theorem isEpsWSNE_equil2x2_iff : IsEpsWSNE (equil2x2 (theta1 G) (theta2 G)) μ
    (fun p _ ↦ equilEps G ε p) ↔ IsEpsWSNE G μ (fun p _ ↦ ε p) :=
  equilEmbed_eq_equil2x2 h₀ h₁ ▸ isEpsWSNE_equilEmbed_iff G μ ε
/-- Exact correlated equilibria of `equil2x2 (theta1 G) (theta2 G)` coincide with those of `G`. -/
theorem isCorrelatedEquilibrium_equil2x2_iff :
    IsCorrelatedEquilibrium (equil2x2 (theta1 G) (theta2 G)) σ ↔ IsCorrelatedEquilibrium G σ :=
  equilEmbed_eq_equil2x2 h₀ h₁ ▸ isCorrelatedEquilibrium_equilEmbed_iff G σ
/-- Exact mixed Nash equilibria of `equil2x2 (theta1 G) (theta2 G)` coincide with those of `G`. -/
theorem isMixedNashEquilibrium_equil2x2_iff :
    IsMixedNashEquilibrium (equil2x2 (theta1 G) (theta2 G)) μ ↔ IsMixedNashEquilibrium G μ :=
  equilEmbed_eq_equil2x2 h₀ h₁ ▸ isMixedNashEquilibrium_equilEmbed_iff G μ
end Equil2x2Invariance

/-- `equil2x2` is $2\pi$-periodic in both angle coordinates. -/
theorem equil2x2_periodic (θ₁ θ₂ : ℝ) (k₁ k₂ : ℤ) :
    equil2x2 (θ₁ + k₁ * (2 * pi)) (θ₂ + k₂ * (2 * pi)) = equil2x2 θ₁ θ₂ := by
  have hs (x : ℝ) (k : ℤ) := add_right_comm x (k * (2 * pi)) (pi / 4) ▸
    Real.sin_add_int_mul_two_pi (x + pi / 4) k
  have hc (x : ℝ) (k : ℤ) := add_right_comm x (k * (2 * pi)) (pi / 4) ▸
    Real.cos_add_int_mul_two_pi (x + pi / 4) k
  ext p a; rw [← mkProfile2x2_eta a]; generalize a 0 = i, a 1 = j
  (fin_cases p <;> fin_cases i <;> fin_cases j) <;>
    simp [equil2x2, equil2x2Player1, equil2x2Player2, hs, hc]
/-- `equil2x2` is injective on the half-open torus domain `(-π, π] × (-π, π]`. -/
theorem injOn_equil2x2_Ioc :
    InjOn (fun Θ : ℝ × ℝ ↦ equil2x2 Θ.1 Θ.2) (Ioc (-pi) pi ×ˢ Ioc (-pi) pi) := by
  have hinj {α β : ℝ} (hα : α ∈ Ioc (-pi) pi) (hβ : β ∈ Ioc (-pi) pi)
      (hs : sin (α + pi / 4) = sin (β + pi / 4)) (hc : cos (α + pi / 4) = cos (β + pi / 4)) :
      α = β := by
    rw [← Real.arctan2_sin_cos hα, ← Real.arctan2_sin_cos hβ, show α = α + pi / 4 - pi / 4 by ring,
      show β = β + pi / 4 - pi / 4 by ring, Real.sin_sub, Real.sin_sub, Real.cos_sub, Real.cos_sub,
      hs, hc]
  intro ΘA hA ΘB hB heq; have h2 : sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr (by positivity)
  have ev (p i j : Fin 2) := congr_fun (congr_fun heq p) (mkProfile2x2 i j)
  exact Prod.ext (hinj hA.1 hB.1
    (by simpa [equil2x2, equil2x2Player1, div_left_inj₀ h2] using ev 0 0 0)
    (by simpa [equil2x2, equil2x2Player1, div_left_inj₀ h2] using ev 0 0 1)) (hinj hA.2 hB.2
    (by simpa [equil2x2, equil2x2Player2, div_left_inj₀ h2] using ev 1 0 0)
    (by simpa [equil2x2, equil2x2Player2, div_left_inj₀ h2] using ev 1 1 0))

/-- Positive playerwise affine equivalence to an everywhere-zero-sum $N$-player game. -/
def IsInvariantZeroSum {ι : Type*} [Fintype ι] {A : ι → Type*} (G : ι → (∀ j, A j) → ℝ) : Prop :=
  ∃ (s : ι → ℝ) (b : ∀ p, (∀ j : {j // j ≠ p}, A j.1) → ℝ),
    (∀ p, 0 < s p) ∧ ∀ a, ∑ p, affineTransform G s b p a = 0
/-- Positive playerwise affine equivalence to an identical-payoff $N$-player game. -/
def IsInvariantCommonPayoff {ι : Type*} {A : ι → Type*} (G : ι → (∀ j, A j) → ℝ) : Prop :=
  ∃ (s : ι → ℝ) (b : ∀ p, (∀ j : {j // j ≠ p}, A j.1) → ℝ),
    (∀ p, 0 < s p) ∧ ∀ p q a, affineTransform G s b p a = affineTransform G s b q a
/-- On nonempty action sets, `IsInvariantCommonPayoff` iff positive-weight potential game. -/
theorem isInvariantCommonPayoff_iff_weightedPotential {ι : Type*} [DecidableEq ι]
    {A : ι → Type*} [∀ j, Nonempty (A j)] (G : ι → (∀ j, A j) → ℝ) :
    IsInvariantCommonPayoff G ↔ ∃ (w : ι → ℝ) (Φ : (∀ j, A j) → ℝ),
      (∀ p, 0 < w p) ∧ IsWeightedPotentialOn (fun _ ↦ univ) G w Φ := by
  refine ⟨fun ⟨s, b, hs, hcomm⟩ ↦ ?_, fun ⟨w, Φ, hw, hpot⟩ ↦ ?_⟩
  · by_cases hι : Nonempty ι
    · obtain ⟨p₀⟩ := hι; refine ⟨fun p ↦ (s p)⁻¹, fun a ↦ affineTransform G s b p₀ a,
        fun p ↦ inv_pos.mpr (hs p), isWeightedPotentialOn_iff.mpr fun x _ p y _ ↦ ?_⟩
      rw [← hcomm p p₀ (Function.update x p y), ← hcomm p p₀ x, affineTransform_apply,
        affineTransform_apply, restrictOther_update_self]; field_simp [(hs p).ne']; ring
    · have := not_nonempty_iff.mp hι
      exact ⟨isEmptyElim, 0, isEmptyElim, isWeightedPotentialOn_iff.mpr fun _ _ ↦ isEmptyElim⟩
  · let x₀ : ∀ j, A j := fun j ↦ Classical.arbitrary (A j)
    let lift (p : ι) (r : ∀ j : {j // j ≠ p}, A j.1) : ∀ j, A j :=
      fun j ↦ if h : j = p then x₀ j else r ⟨j, h⟩
    have hEq (p : ι) (a : ∀ j, A j) : affineTransform G (fun q ↦ (w q)⁻¹)
        (fun q r ↦ Φ (lift q r) - (w q)⁻¹ * G q (lift q r)) p a = Φ a := by
      have hlift : lift p (restrictOther a p) = Function.update a p (x₀ p) := by
        ext j; rcases eq_or_ne j p with rfl | h <;> simp [lift, restrictOther_apply, *]
      have hs := isWeightedPotentialOn_iff.mp hpot a (fun _ _ ↦ trivial) p (x₀ p) trivial
      rw [affineTransform_apply, hlift]; linarith [show (w p)⁻¹ *
        (G p (Function.update a p (x₀ p)) - G p a) = Φ (Function.update a p (x₀ p)) - Φ a by
        rw [hs, inv_mul_cancel_left₀ (hw p).ne']]
    exact ⟨_, _, fun p ↦ inv_pos.mpr (hw p), fun p q a ↦ (hEq p a).trans (hEq q a).symm⟩
/-- $2\times 2$ invariant-common-payoff games coincide with positive-weight potential games. -/
theorem isInvariantCommonPayoff_2x2_iff_weightedPotential (G : Game2x2) :
    IsInvariantCommonPayoff G ↔ ∃ (w : Fin 2 → ℝ) (Φ : (Fin 2 → Fin 2) → ℝ),
      (∀ p, 0 < w p) ∧ IsWeightedPotentialOn (fun _ ↦ univ) G w Φ :=
  isInvariantCommonPayoff_iff_weightedPotential G
/-- Alternating $2\times 2$ cross-difference $f(0, 0) - f(0, 1) - f(1, 0) + f(1, 1)$. -/
def crossDiff2x2 (f : (Fin 2 → Fin 2) → ℝ) : ℝ := f ![0, 0] - f ![0, 1] - f ![1, 0] + f ![1, 1]
/-- Cross-difference of player `0` in `equil2x2 θ₁ θ₂` equals `2 * sin θ₁`. -/
theorem crossDiff2x2_equil2x2_zero (θ₁ θ₂ : ℝ) : crossDiff2x2 (equil2x2 θ₁ θ₂ 0) = 2 * sin θ₁ := by
  have h2 : sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr (by positivity)
  simp only [crossDiff2x2, equil2x2, ofMatrices2x2_zero, equil2x2Player1, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, sin_add, cos_add, sin_pi_div_four, cos_pi_div_four]
  field_simp [h2]; ring
/-- Cross-difference of player `1` in `equil2x2 θ₁ θ₂` equals `2 * sin θ₂`. -/
theorem crossDiff2x2_equil2x2_one (θ₁ θ₂ : ℝ) : crossDiff2x2 (equil2x2 θ₁ θ₂ 1) = 2 * sin θ₂ := by
  have h2 : sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr (by positivity)
  simp only [crossDiff2x2, equil2x2, ofMatrices2x2_one, equil2x2Player2, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, sin_add, cos_add, sin_pi_div_four, cos_pi_div_four]
  field_simp [h2]; ring
private theorem isInvariantCommonPayoff_2x2_iff_crossDiff (G : Game2x2) :
    IsInvariantCommonPayoff G ↔
      ∃ s₀ > 0, ∃ s₁ > 0, s₀ * crossDiff2x2 (G 0) = s₁ * crossDiff2x2 (G 1) := by
  refine ⟨fun ⟨s, b, hs, hcomm⟩ ↦ ⟨s 0, hs 0, s 1, hs 1, ?_⟩, fun ⟨s₀, hs₀, s₁, hs₁, hcd⟩ ↦ ?_⟩
  · have hr0 (j : Fin 2) : restrictOther ![1, j] 0 = restrictOther ![0, j] 0 := by
      ext ⟨k, hk⟩; rcases fin2_cases k with rfl | rfl <;> first | contradiction | rfl
    have hr1 (i : Fin 2) : restrictOther ![i, 1] 1 = restrictOther ![i, 0] 1 := by
      ext ⟨k, hk⟩; rcases fin2_cases k with rfl | rfl <;> first | contradiction | rfl
    have := hcomm 0 1 ![0, 0]; have := hcomm 0 1 ![0, 1]
    have := hcomm 0 1 ![1, 0]; have := hcomm 0 1 ![1, 1]
    simp only [affineTransform_apply, hr0, hr1] at *; simp only [crossDiff2x2]; linarith
  · let H (a : Fin 2 → Fin 2) : ℝ := s₀ * G 0 a - s₁ * G 1 a
    let b : ∀ p : Fin 2, ({j // j ≠ p} → Fin 2) → ℝ
      | 0, r => -H ![0, r ⟨1, by decide⟩] | 1, r => H ![r ⟨0, by decide⟩, 0] - H ![0, 0]
    have h01 (a : Fin 2 → Fin 2) :
        affineTransform G ![s₀, s₁] b 0 a = affineTransform G ![s₀, s₁] b 1 a := by
      rw [affineTransform_apply, affineTransform_apply, show a = ![a 0, a 1] from
        (mkProfile2x2_eta a).symm]; generalize a 0 = i, a 1 = j
      simp only [crossDiff2x2] at hcd; (rcases fin2_cases i with rfl | rfl) <;>
        (rcases fin2_cases j with rfl | rfl) <;> simp only [b, H, restrictOther_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one] <;> linarith
    exact ⟨![s₀, s₁], b, fun | 0 => hs₀ | 1 => hs₁,
      fun | 0, 0, _ | 1, 1, _ => rfl | 0, 1, a => h01 a | 1, 0, a => (h01 a).symm⟩
private theorem exists_pos_mul_eq_iff {x y : ℝ} :
    (∃ s₀ > 0, ∃ s₁ > 0, s₀ * (2 * x) = s₁ * (2 * y)) ↔ 0 < x * y ∨ (x = 0 ∧ y = 0) := by
  refine ⟨fun ⟨s₀, hs₀, s₁, hs₁, h⟩ ↦ ?_, fun h ↦ h.elim (fun hxy ↦ ?_)
    fun ⟨hx, hy⟩ ↦ ⟨1, zero_lt_one, 1, zero_lt_one, by simp [hx, hy]⟩⟩
  · exact (eq_or_ne x 0).elim (fun hx ↦ Or.inr ⟨hx, by rw [hx] at h; nlinarith⟩) fun hx ↦
      Or.inl (by have := congr_arg (· * x) h; nlinarith [mul_pos hs₀ (sq_pos_of_ne_zero hx)])
  · have hy : y ≠ 0 := fun hz ↦ by rw [hz, mul_zero] at hxy; linarith
    exact ⟨1, zero_lt_one, x / y, div_pos_iff.mpr (mul_pos_iff.mp hxy), by field_simp⟩
/-- Sharp characterization of invariant-common-payoff games in `equil2x2`. -/
theorem isInvariantCommonPayoff_equil2x2_iff (θ₁ θ₂ : ℝ) :
    IsInvariantCommonPayoff (equil2x2 θ₁ θ₂) ↔ 0 < sin θ₁ * sin θ₂ ∨ (sin θ₁ = 0 ∧ sin θ₂ = 0) := by
  rw [isInvariantCommonPayoff_2x2_iff_crossDiff, crossDiff2x2_equil2x2_zero,
    crossDiff2x2_equil2x2_one, exists_pos_mul_eq_iff]
/-- Sharp characterization of invariant-zero-sum games in `equil2x2`. -/
theorem isInvariantZeroSum_equil2x2_iff (θ₁ θ₂ : ℝ) :
    IsInvariantZeroSum (equil2x2 θ₁ θ₂) ↔ sin θ₁ * sin θ₂ < 0 ∨ (sin θ₁ = 0 ∧ sin θ₂ = 0) := by
  have hneg (G : Game2x2) : IsInvariantZeroSum G ↔
      IsInvariantCommonPayoff (fun p a ↦ if p = 0 then G 0 a else -G 1 a) :=
    ⟨fun ⟨s, b, hs, hsum⟩ ↦ ⟨s, fun | 0, r => b 0 r | 1, r => -b 1 r, hs, fun p q a ↦ by
      have := hsum a; simp [Fin.sum_univ_two, affineTransform_apply] at this
      fin_cases p <;> fin_cases q <;> simp [affineTransform_apply] <;> linarith⟩,
     fun ⟨s, b, hs, hcomm⟩ ↦ ⟨s, fun | 0, r => b 0 r | 1, r => -b 1 r, hs, fun a ↦ by
      have := hcomm 0 1 a; simp [Fin.sum_univ_two, affineTransform_apply] at this ⊢; linarith⟩⟩
  rw [hneg, isInvariantCommonPayoff_2x2_iff_crossDiff]
  have h1 : crossDiff2x2 (fun a ↦ -equil2x2 θ₁ θ₂ 1 a) = 2 * (-sin θ₂) := by
    have := crossDiff2x2_equil2x2_one θ₁ θ₂; simp only [crossDiff2x2] at this ⊢; linarith
  simp only [↓reduceIte, show (1 : Fin 2) = 0 ↔ False by decide]
  rw [crossDiff2x2_equil2x2_zero, h1, exists_pos_mul_eq_iff, mul_neg, neg_pos, neg_eq_zero]
/-- When `sin θ₁ * sin θ₂ < 0`, `equil2x2 θ₁ θ₂` is invariant-zero-sum. -/
theorem isInvariantZeroSum_equil2x2_of_sin_mul_neg {θ₁ θ₂ : ℝ} (h : sin θ₁ * sin θ₂ < 0) :
    IsInvariantZeroSum (equil2x2 θ₁ θ₂) := (isInvariantZeroSum_equil2x2_iff θ₁ θ₂).mpr (Or.inl h)
/-- When `0 < sin θ₁ * sin θ₂`, `equil2x2 θ₁ θ₂` is invariant-common-payoff. -/
theorem isInvariantCommonPayoff_equil2x2_of_sin_mul_pos {θ₁ θ₂ : ℝ} (h : 0 < sin θ₁ * sin θ₂) :
    IsInvariantCommonPayoff (equil2x2 θ₁ θ₂) :=
  (isInvariantCommonPayoff_equil2x2_iff θ₁ θ₂).mpr (Or.inl h)
/-- Dominant-strategy games (`sin θ₁ = sin θ₂ = 0`) are invariant-zero-sum and common-payoff. -/
theorem dominant_isInvariantZeroSum_and_commonPayoff {θ₁ θ₂ : ℝ} (h₁ : sin θ₁ = 0)
    (h₂ : sin θ₂ = 0) : IsInvariantZeroSum (equil2x2 θ₁ θ₂) ∧
      IsInvariantCommonPayoff (equil2x2 θ₁ θ₂) :=
  ⟨(isInvariantZeroSum_equil2x2_iff θ₁ θ₂).mpr (Or.inr ⟨h₁, h₂⟩),
   (isInvariantCommonPayoff_equil2x2_iff θ₁ θ₂).mpr (Or.inr ⟨h₁, h₂⟩)⟩
/-- `equil2x2 θ₁ θ₂` is invariant-zero-sum and common-payoff iff `sin θ₁ = 0 ∧ sin θ₂ = 0`. -/
theorem isInvariantZeroSum_and_commonPayoff_equil2x2_iff (θ₁ θ₂ : ℝ) :
    IsInvariantZeroSum (equil2x2 θ₁ θ₂) ∧ IsInvariantCommonPayoff (equil2x2 θ₁ θ₂) ↔
      sin θ₁ = 0 ∧ sin θ₂ = 0 := by
  rw [isInvariantZeroSum_equil2x2_iff, isInvariantCommonPayoff_equil2x2_iff]
  exact ⟨fun ⟨h1, h2⟩ ↦ h1.elim (fun _ ↦ h2.elim (fun _ ↦ by linarith) id) id,
    fun h ↦ ⟨Or.inr h, Or.inr h⟩⟩
/-- Every diagonal game `equil2x2 θ θ` is player-symmetric and invariant-common-payoff. -/
theorem isSymmetric_equil2x2_imp_commonPayoff (θ : ℝ) :
    IsPermInvariant (equil2x2 θ θ) ∧ IsInvariantCommonPayoff (equil2x2 θ θ) := by
  refine ⟨isPermInvariant_iff.mpr fun σ i x ↦ ?_, (isInvariantCommonPayoff_equil2x2_iff θ θ).mpr
    ((ne_or_eq (sin θ) 0).imp (fun hs ↦ mul_self_pos.mpr hs) fun hs ↦ ⟨hs, hs⟩)⟩
  have hσ := (by decide : ∀ τ : Equiv.Perm (Fin 2), τ = 1 ∨ τ = Equiv.swap 0 1) σ
  rw [← mkProfile2x2_eta x]; generalize x 0 = a₀, x 1 = a₁
  (rcases hσ with rfl | rfl) <;> (fin_cases i <;> fin_cases a₀ <;> fin_cases a₁) <;>
    simp [permuteProfile_apply, equil2x2, equil2x2Player1, equil2x2Player2]

/-- Circular arc-length distance $\min(|\theta_A - \theta_B|, 2\pi - |\theta_A - \theta_B|)$. -/
noncomputable def circleDist (θA θB : ℝ) : ℝ := min |θA - θB| (2 * pi - |θA - θB|)
private theorem arccos_cos_eq_min_abs {x : ℝ} (hx : |x| ≤ 2 * pi) :
    arccos (cos x) = circleDist x 0 := by
  rw [circleDist, sub_zero, ← Real.cos_abs x]; by_cases hle : |x| ≤ pi
  · rw [min_eq_left (by linarith), Real.arccos_cos (abs_nonneg x) hle]
  · push Not at hle; rw [min_eq_right (by linarith), show 2 * pi - |x| = -(|x| - 2 * pi) by ring,
      ← Real.arccos_cos (x := -(|x| - 2 * pi)) (by linarith) (by linarith), Real.cos_neg,
      Real.cos_sub_two_pi]
/-- Player `0`'s spherical distance in `equil2x2` equals `circleDist θ₁A θ₁B` for `|Δθ₁| ≤ 2π`. -/
theorem equilPlayerDist_equil2x2_zero {θ₁A θ₂A θ₁B θ₂B : ℝ} (h : |θ₁A - θ₁B| ≤ 2 * pi) :
    equilPlayerDist (equil2x2 θ₁A θ₂A) (equil2x2 θ₁B θ₂B) 0 = circleDist θ₁A θ₁B := by
  have h2 : sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr (by positivity)
  have hinner : frobInner (equil2x2 θ₁A θ₂A 0) (equil2x2 θ₁B θ₂B 0) = cos (θ₁A - θ₁B) := by
    rw [frobInner_apply, sum_profiles2x2]; simp only [equil2x2, ofMatrices2x2_zero,
      mkProfile2x2_zero, mkProfile2x2_one, equil2x2Player1, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, show θ₁A - θ₁B = (θ₁A + pi / 4) - (θ₁B + pi / 4) by ring, Real.cos_sub]
    field_simp [h2]; rw [Real.sq_sqrt (by positivity)]; ring
  rw [equilPlayerDist_apply, equilEmbed_equil2x2, equilEmbed_equil2x2, hinner,
    arccos_cos_eq_min_abs h, circleDist, circleDist, sub_zero]
/-- Player `1`'s spherical distance in `equil2x2` equals `circleDist θ₂A θ₂B` for `|Δθ₂| ≤ 2π`. -/
theorem equilPlayerDist_equil2x2_one {θ₁A θ₂A θ₁B θ₂B : ℝ} (h : |θ₂A - θ₂B| ≤ 2 * pi) :
    equilPlayerDist (equil2x2 θ₁A θ₂A) (equil2x2 θ₁B θ₂B) 1 = circleDist θ₂A θ₂B := by
  rw [← equilPlayerDist_equil2x2_zero (θ₂A := θ₁A) (θ₂B := θ₁B) h]
  simp only [equilPlayerDist_apply, equilEmbed_equil2x2, frobInner_apply, sum_profiles2x2,
    equil2x2_one_eq_zero_swap]; ring_nf
/-- Two-circle $L_p$ distance on angle pairs. -/
noncomputable def dist2x2 (p : ℝ) (ΘA ΘB : ℝ × ℝ) : ℝ :=
  ((circleDist ΘA.1 ΘB.1) ^ p + (circleDist ΘA.2 ΘB.2) ^ p) ^ (1 / p)
private theorem abs_sub_le_two_pi_of_mem_Icc {x y : ℝ} (hx : x ∈ Icc (-pi) pi)
    (hy : y ∈ Icc (-pi) pi) : |x - y| ≤ 2 * pi :=
  abs_le.mpr ⟨by linarith [hx.1, hy.2], by linarith [hx.2, hy.1]⟩
/-- On `[-π, π]²`, ambient `equilGameDist` on `equil2x2` equals `dist2x2 2`. -/
theorem equilGameDist_equil2x2_eq_dist2x2 {ΘA ΘB : ℝ × ℝ}
    (hA : ΘA ∈ Icc (-pi) pi ×ˢ Icc (-pi) pi) (hB : ΘB ∈ Icc (-pi) pi ×ˢ Icc (-pi) pi) :
    equilGameDist (equil2x2 ΘA.1 ΘA.2) (equil2x2 ΘB.1 ΘB.2) = dist2x2 2 ΘA ΘB := by
  rw [equilGameDist_apply, Fin.sum_univ_two,
    equilPlayerDist_equil2x2_zero (abs_sub_le_two_pi_of_mem_Icc hA.1 hB.1),
    equilPlayerDist_equil2x2_one (abs_sub_le_two_pi_of_mem_Icc hA.2 hB.2),
    Real.sqrt_eq_rpow, dist2x2, Real.rpow_two, Real.rpow_two]
/-- Antipodal circle translation $\mathrm{mod}(\theta + 2\pi, 2\pi) - \pi \in [-\pi, \pi)$. -/
noncomputable def oppositeAngle (θ : ℝ) : ℝ := toIcoMod Real.two_pi_pos 0 (θ + 2 * pi) - pi
/-- `oppositeAngle θ` always lies in the half-open interval `[-π, π)`. -/
theorem oppositeAngle_mem_Ico (θ : ℝ) : oppositeAngle θ ∈ Ico (-pi) pi := by
  have hm := toIcoMod_mem_Ico' Real.two_pi_pos (θ + 2 * pi)
  rw [oppositeAngle]; exact ⟨by linarith [hm.1], by linarith [hm.2]⟩
/-- For `θ ∈ [-π, π]`, `oppositeAngle θ` lies at circular distance `π` from `θ`. -/
theorem circleDist_oppositeAngle {θ : ℝ} (hθ : θ ∈ Icc (-pi) pi) :
    circleDist θ (oppositeAngle θ) = pi := by
  rw [oppositeAngle, (toIcoMod_periodic Real.two_pi_pos 0) θ]; by_cases h0 : θ < 0
  · rw [← (toIcoMod_periodic Real.two_pi_pos 0) θ, (toIcoMod_eq_self Real.two_pi_pos).mpr
      ⟨by linarith [hθ.1], by linarith⟩, circleDist, show θ - (θ + 2 * pi - pi) = -pi by ring,
      abs_neg, abs_of_pos Real.pi_pos, show 2 * pi - pi = pi by ring, min_self]
  · push Not at h0; rw [(toIcoMod_eq_self Real.two_pi_pos).mpr
      ⟨h0, by linarith [hθ.2, Real.pi_pos]⟩, circleDist, show θ - (θ - pi) = pi by ring,
      abs_of_pos Real.pi_pos, show 2 * pi - pi = pi by ring, min_self]
private theorem circleDist_nonneg_of_mem_Icc {x y : ℝ} (hx : x ∈ Icc (-pi) pi)
    (hy : y ∈ Icc (-pi) pi) : 0 ≤ circleDist x y :=
  le_min (abs_nonneg _) (by linarith [abs_sub_le_two_pi_of_mem_Icc hx hy])
private theorem dist2x2_max_aux {p : ℝ} (hp : 1 ≤ p) {ΘA ΘB : ℝ × ℝ}
    (hA : ΘA ∈ Ico (-pi) pi ×ˢ Ico (-pi) pi) (hB : ΘB ∈ Ico (-pi) pi ×ˢ Ico (-pi) pi) :
    dist2x2 p ΘA ΘB ≤ (2 : ℝ) ^ (1 / p) * pi ∧ (dist2x2 p ΘA ΘB = (2 : ℝ) ^ (1 / p) * pi ↔
      ΘB = (oppositeAngle ΘA.1, oppositeAngle ΘA.2)) := by
  have hp0 : 0 < p := by linarith
  have hpi (x y : ℝ) : circleDist x y ≤ pi := by
    rw [circleDist]; linarith [min_le_left |x - y| (2 * pi - |x - y|),
      min_le_right |x - y| (2 * pi - |x - y|)]
  have hd1 := circleDist_nonneg_of_mem_Icc ⟨hA.1.1, hA.1.2.le⟩ ⟨hB.1.1, hB.1.2.le⟩
  have hd2 := circleDist_nonneg_of_mem_Icc ⟨hA.2.1, hA.2.2.le⟩ ⟨hB.2.1, hB.2.2.le⟩
  have hrhs : (2 : ℝ) ^ (1 / p) * pi = (2 * pi ^ p) ^ (1 / p) := by
    rw [Real.mul_rpow (by positivity) (by positivity), one_div,
      Real.rpow_rpow_inv Real.pi_pos.le hp0.ne']
  have hle1 := Real.rpow_le_rpow hd1 (hpi ΘA.1 ΘB.1) hp0.le
  have hle2 := Real.rpow_le_rpow hd2 (hpi ΘA.2 ΘB.2) hp0.le
  have heq_pi {x y : ℝ} (hx : x ∈ Ico (-pi) pi) (hy : y ∈ Ico (-pi) pi) (hd : circleDist x y = pi) :
      y = oppositeAngle x := by
    have hz := oppositeAngle_mem_Ico x; have := le_min_iff.mp hd.ge
    have := le_min_iff.mp (circleDist_oppositeAngle ⟨hx.1, hx.2.le⟩).ge
    rcases abs_cases (x - y) with ⟨_, _⟩ | ⟨_, _⟩ <;>
      rcases abs_cases (x - oppositeAngle x) with ⟨⟩ | ⟨⟩ <;> linarith [hy.1, hy.2, hz.1, hz.2]
  refine ⟨hrhs ▸ Real.rpow_le_rpow (by positivity) (by linarith) (by positivity),
    ⟨fun heq ↦ ?_, fun h ↦ by rw [h, dist2x2, circleDist_oppositeAngle ⟨hA.1.1, hA.1.2.le⟩,
      circleDist_oppositeAngle ⟨hA.2.1, hA.2.2.le⟩, ← two_mul, hrhs]⟩⟩
  rw [dist2x2, hrhs] at heq; have hpow := congr_arg (fun z : ℝ ↦ z ^ p) heq
  rw [one_div, Real.rpow_inv_rpow (by positivity) hp0.ne',
    Real.rpow_inv_rpow (by positivity) hp0.ne'] at hpow; exact Prod.ext
    (heq_pi hA.1 hB.1 (by
      by_contra hne; linarith [Real.rpow_lt_rpow hd1 (lt_of_le_of_ne (hpi _ _) hne) hp0]))
    (heq_pi hA.2 hB.2 (by
      by_contra hne; linarith [Real.rpow_lt_rpow hd2 (lt_of_le_of_ne (hpi _ _) hne) hp0]))
/-- Upper bound `2 ^ (1 / p) * π` on `dist2x2 p ΘA ΘB` for `1 ≤ p` and `ΘA, ΘB ∈ [-π, π)²`. -/
theorem dist2x2_le_two_rpow_mul_pi {p : ℝ} (hp : 1 ≤ p) {ΘA ΘB : ℝ × ℝ}
    (hA : ΘA ∈ Ico (-pi) pi ×ˢ Ico (-pi) pi) (hB : ΘB ∈ Ico (-pi) pi ×ˢ Ico (-pi) pi) :
    dist2x2 p ΘA ΘB ≤ (2 : ℝ) ^ (1 / p) * pi := (dist2x2_max_aux hp hA hB).1
/-- On `[-π, π)²` with `1 ≤ p`, `dist2x2 p ΘA ΘB` attains `2 ^ (1 / p) * π` iff `ΘB` is opposite. -/
theorem dist2x2_eq_max_iff_oppositeAngle {p : ℝ} (hp : 1 ≤ p) {ΘA ΘB : ℝ × ℝ}
    (hA : ΘA ∈ Ico (-pi) pi ×ˢ Ico (-pi) pi) (hB : ΘB ∈ Ico (-pi) pi ×ˢ Ico (-pi) pi) :
    dist2x2 p ΘA ΘB = (2 : ℝ) ^ (1 / p) * pi ↔ ΘB = (oppositeAngle ΘA.1, oppositeAngle ΘA.2) :=
  (dist2x2_max_aux hp hA hB).2

/-- Player 1 strategy permutation $(\theta_1, \theta_2) \mapsto (\theta_1 + \pi, -\theta_2)$. -/
noncomputable def symPerm1 (Θ : ℝ × ℝ) : ℝ × ℝ := (Θ.1 + pi, -Θ.2)
/-- Player 2 strategy permutation $(\theta_1, \theta_2) \mapsto (-\theta_1, \theta_2 + \pi)$. -/
noncomputable def symPerm2 (Θ : ℝ × ℝ) : ℝ × ℝ := (-Θ.1, Θ.2 + pi)
/-- Player swap $(\theta_1, \theta_2) \mapsto (\theta_2, \theta_1)$. -/
def symSwapPlayers (Θ : ℝ × ℝ) : ℝ × ℝ := (Θ.2, Θ.1)
/-- Permuting player `0`'s strategies maps `equil2x2 θ₁ θ₂` to `equil2x2 (θ₁ + π) (-θ₂)`. -/
theorem equil2x2_swap_strat_zero (θ₁ θ₂ : ℝ) :
    (fun p a ↦ equil2x2 θ₁ θ₂ p (Function.update a 0 (Equiv.swap 0 1 (a 0)))) =
      equil2x2 (θ₁ + pi) (-θ₂) := by
  ext p a; rw [update_zero_mkProfile2x2, ← mkProfile2x2_eta a]; generalize a 0 = i, a 1 = j
  (fin_cases p <;> fin_cases i <;> fin_cases j) <;> simp [equil2x2, equil2x2Player1,
    equil2x2Player2, sin_add, cos_add, sin_pi_div_four, cos_pi_div_four] <;> ring
/-- Permuting player `1`'s strategies maps `equil2x2 θ₁ θ₂` to `equil2x2 (-θ₁) (θ₂ + π)`. -/
theorem equil2x2_swap_strat_one (θ₁ θ₂ : ℝ) :
    (fun p a ↦ equil2x2 θ₁ θ₂ p (Function.update a 1 (Equiv.swap 0 1 (a 1)))) =
      equil2x2 (-θ₁) (θ₂ + pi) := by
  ext p a; rw [update_one_mkProfile2x2, ← mkProfile2x2_eta a]; generalize a 0 = i, a 1 = j
  (fin_cases p <;> fin_cases i <;> fin_cases j) <;> simp [equil2x2, equil2x2Player1,
    equil2x2Player2, sin_add, cos_add, sin_pi_div_four, cos_pi_div_four] <;> ring
/-- Swapping the two players transforms `equil2x2 θ₁ θ₂` to `equil2x2 θ₂ θ₁`. -/
theorem equil2x2_swap_players (θ₁ θ₂ : ℝ) :
    (fun p a ↦ equil2x2 θ₁ θ₂ (Equiv.swap 0 1 p) (permuteProfile (Equiv.swap 0 1) a)) =
      equil2x2 θ₂ θ₁ := by ext p a; rw [← mkProfile2x2_eta a]; generalize a 0 = i, a 1 = j; (
    fin_cases p <;> fin_cases i <;> fin_cases j) <;>
    simp [permuteProfile_apply, equil2x2, equil2x2Player1, equil2x2Player2]

/-- Wrap an angle modulo `2 * π` into `(-π, π]`. -/
noncomputable def wrapIocPi (θ : ℝ) : ℝ := toIocMod Real.two_pi_pos (-pi) θ
/-- Coordinatewise modulo-`2 * π` wrapping into `(-π, π] × (-π, π]`. -/
noncomputable def wrapPairIocPi (Θ : ℝ × ℝ) : ℝ × ℝ := (wrapIocPi Θ.1, wrapIocPi Θ.2)
private theorem wrapIocPi_mem_Ioc (θ : ℝ) : wrapIocPi θ ∈ Ioc (-pi) pi := by
  simpa [wrapIocPi, show -pi + 2 * pi = pi by ring] using toIocMod_mem_Ioc Real.two_pi_pos (-pi) θ
private theorem wrapIocPi_eq_self {θ : ℝ} (h : θ ∈ Ioc (-pi) pi) : wrapIocPi θ = θ :=
  (toIocMod_eq_self Real.two_pi_pos).mpr (by simpa [show -pi + 2 * pi = pi by ring] using h)
private theorem wrapIocPi_eq_iff (a b : ℝ) :
    wrapIocPi a = wrapIocPi b ↔ ∃ n : ℤ, b - a = n * (2 * pi) := by
  simpa [wrapIocPi, zsmul_eq_mul] using (toIocMod_eq_toIocMod Real.two_pi_pos (a := -pi))
/-- Unwrapped action of the 8-element dihedral group $D_4$ on angle pairs. -/
noncomputable def symRaw2x2 : Fin 8 → ℝ × ℝ → ℝ × ℝ
  | 0, Θ => Θ | 1, Θ => symPerm1 Θ | 2, Θ => symPerm2 Θ | 3, Θ => (-Θ.1 + pi, -Θ.2 + pi)
  | 4, Θ => symSwapPlayers Θ | 5, Θ => symSwapPlayers (symPerm1 Θ)
  | 6, Θ => symSwapPlayers (symPerm2 Θ) | 7, Θ => (-Θ.2 + pi, -Θ.1 + pi)
/-- Action of the 8-element dihedral symmetry group $D_4$ modulo $2\pi$ in `(-π, π]²`. -/
noncomputable def symGroup2x2 (k : Fin 8) (Θ : ℝ × ℝ) : ℝ × ℝ := wrapPairIocPi (symRaw2x2 k Θ)
private theorem fin8_cases (k : Fin 8) :
    k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 := by fin_cases k <;> simp
private theorem symGroup2x2_mem_Ioc (k : Fin 8) (Θ : ℝ × ℝ) :
    symGroup2x2 k Θ ∈ Ioc (-pi) pi ×ˢ Ioc (-pi) pi := ⟨wrapIocPi_mem_Ioc _, wrapIocPi_mem_Ioc _⟩
private theorem symGroup2x2_wrapPairIocPi (k : Fin 8) (X : ℝ × ℝ) :
    symGroup2x2 k (wrapPairIocPi X) = symGroup2x2 k X := by
  have h1 (u : ℝ) : wrapIocPi (wrapIocPi u) = wrapIocPi u :=
    toIocMod_toIocMod Real.two_pi_pos (-pi) (-pi) u
  have hna (u c : ℝ) : wrapIocPi (-wrapIocPi u + c) = wrapIocPi (-u + c) :=
    (wrapIocPi_eq_iff _ _).mpr ⟨-toIocDiv Real.two_pi_pos (-pi) u,
      by rw [wrapIocPi, toIocMod, zsmul_eq_mul]; push_cast; ring⟩
  have h2 (u : ℝ) : wrapIocPi (-wrapIocPi u) = wrapIocPi (-u) := by simpa using hna u 0
  have h3 (u : ℝ) : wrapIocPi (wrapIocPi u + pi) = wrapIocPi (u + pi) :=
    (wrapIocPi_eq_iff _ _).mpr ⟨toIocDiv Real.two_pi_pos (-pi) u,
      by rw [wrapIocPi, toIocMod, zsmul_eq_mul]; ring⟩
  (rcases fin8_cases k with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;>
    simp only [symGroup2x2, symRaw2x2, wrapPairIocPi, symPerm1, symPerm2, symSwapPlayers,
      h1, h2, h3, hna]
private def symMul : Fin 8 → Fin 8 → Fin 8
  | 0 => ![0, 1, 2, 3, 4, 5, 6, 7] | 1 => ![1, 0, 3, 2, 6, 7, 4, 5]
  | 2 => ![2, 3, 0, 1, 5, 4, 7, 6] | 3 => ![3, 2, 1, 0, 7, 6, 5, 4]
  | 4 => ![4, 5, 6, 7, 0, 1, 2, 3] | 5 => ![5, 4, 7, 6, 2, 3, 0, 1]
  | 6 => ![6, 7, 4, 5, 1, 0, 3, 2] | 7 => ![7, 6, 5, 4, 3, 2, 1, 0]
private theorem symGroup2x2_mul (k j : Fin 8) (Θ : ℝ × ℝ) :
    symGroup2x2 k (symGroup2x2 j Θ) = symGroup2x2 (symMul k j) Θ := by
  rw [show symGroup2x2 j Θ = wrapPairIocPi (symRaw2x2 j Θ) from rfl, symGroup2x2_wrapPairIocPi]
  (rcases fin8_cases k with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;>
    (rcases fin8_cases j with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;>
    ext <;> simp only [symGroup2x2, symRaw2x2, symMul, wrapPairIocPi, symPerm1, symPerm2,
      symSwapPlayers, Matrix.cons_val] <;> rw [wrapIocPi_eq_iff] <;>
    (first | (use 0; push_cast; linarith) | (use 1; push_cast; linarith) |
      (use -1; push_cast; linarith))

/-- Canonical symmetry reduction mapping `Θ` into `-(π / 2) ≤ θ₂* ≤ θ₁* ≤ π / 2`. -/
noncomputable def symReduce2x2 (Θ : ℝ × ℝ) : ℝ × ℝ := let Θ₀ := wrapPairIocPi Θ
  let Θ₁ := if Θ₀.1 ≤ -(pi / 2) ∨ pi / 2 < Θ₀.1 then wrapPairIocPi (symPerm1 Θ₀) else Θ₀
  let Θ₂ := if Θ₁.2 ≤ -(pi / 2) ∨ pi / 2 < Θ₁.2 then wrapPairIocPi (symPerm2 Θ₁) else Θ₁
  if Θ₂.1 < Θ₂.2 then symSwapPlayers Θ₂ else Θ₂
private theorem symReduce2x2_spec (Θ : ℝ × ℝ) : (∃ k : Fin 8, symReduce2x2 Θ = symGroup2x2 k Θ) ∧
    (-(pi / 2) ≤ (symReduce2x2 Θ).2 ∧ (symReduce2x2 Θ).2 ≤ (symReduce2x2 Θ).1 ∧
      (symReduce2x2 Θ).1 ≤ pi / 2) := by
  have hpi := Real.pi_pos
  have hhalf {u : ℝ} (hu : u ∈ Ioc (-pi) pi) (h : u ≤ -(pi / 2) ∨ pi / 2 < u) :
      wrapIocPi (u + pi) ∈ Ioc (-(pi / 2)) (pi / 2) :=
    h.elim (fun hle ↦ by rw [wrapIocPi_eq_self ⟨by linarith [hu.1], by linarith⟩]
                         exact ⟨by linarith [hu.1], by linarith⟩) fun hgt ↦ by
      rw [show u + pi = (u - pi) + 2 * pi by ring, wrapIocPi,
        toIocMod_periodic Real.two_pi_pos (-pi) (u - pi), ← wrapIocPi,
        wrapIocPi_eq_self ⟨by linarith, by linarith [hu.2]⟩]
      exact ⟨by linarith, by linarith [hu.2]⟩
  dsimp only [symReduce2x2]; set Θ₀ := wrapPairIocPi Θ
  have h0 : Θ₀ = symGroup2x2 0 Θ ∧ Θ₀ ∈ Ioc (-pi) pi ×ˢ Ioc (-pi) pi :=
    ⟨rfl, wrapIocPi_mem_Ioc _, wrapIocPi_mem_Ioc _⟩
  set Θ₁ := if Θ₀.1 ≤ -(pi / 2) ∨ pi / 2 < Θ₀.1 then wrapPairIocPi (symPerm1 Θ₀) else Θ₀
  obtain ⟨⟨k1, hk1⟩, h1⟩ : (∃ k, Θ₁ = symGroup2x2 k Θ) ∧
      Θ₁.1 ∈ Ioc (-(pi / 2)) (pi / 2) ∧ Θ₁.2 ∈ Ioc (-pi) pi := by
    dsimp only [Θ₁]; split_ifs with hc1
    · exact ⟨⟨symMul 1 0, h0.1 ▸ symGroup2x2_mul 1 0 Θ⟩, hhalf h0.2.1 hc1, wrapIocPi_mem_Ioc _⟩
    · push Not at hc1; exact ⟨⟨0, h0.1⟩, hc1, h0.2.2⟩
  set Θ₂ := if Θ₁.2 ≤ -(pi / 2) ∨ pi / 2 < Θ₁.2 then wrapPairIocPi (symPerm2 Θ₁) else Θ₁
  obtain ⟨⟨k2, hk2⟩, h2⟩ : (∃ k, Θ₂ = symGroup2x2 k Θ) ∧
      Θ₂.1 ∈ Icc (-(pi / 2)) (pi / 2) ∧ Θ₂.2 ∈ Icc (-(pi / 2)) (pi / 2) := by
    dsimp only [Θ₂]; split_ifs with hc2
    · have hw := hhalf h1.2 hc2; refine ⟨⟨symMul 2 k1, hk1 ▸ symGroup2x2_mul 2 k1 Θ⟩, ?_⟩
      dsimp only [wrapPairIocPi, symPerm2]; rw [wrapIocPi_eq_self ⟨by linarith [h1.1.2], by
        linarith [h1.1.1]⟩]; exact ⟨⟨by linarith [h1.1.2], by linarith [h1.1.1]⟩, hw.1.le, hw.2⟩
    · push Not at hc2; exact ⟨⟨k1, hk1⟩, ⟨h1.1.1.le, h1.1.2⟩, ⟨hc2.1.le, hc2.2⟩⟩
  split_ifs with hswap
  · have hm := symGroup2x2_mem_Ioc k2 Θ
    have h4 : symSwapPlayers Θ₂ = symGroup2x2 (symMul 4 k2) Θ := by
      rw [hk2, ← symGroup2x2_mul 4 k2 Θ]
      exact Prod.ext (wrapIocPi_eq_self hm.2).symm (wrapIocPi_eq_self hm.1).symm
    exact ⟨⟨symMul 4 k2, h4⟩, h2.1.1, hswap.le, h2.2.2⟩
  · exact ⟨⟨k2, hk2⟩, h2.2.1, le_of_not_gt hswap, h2.1.2⟩
/-- `symReduce2x2 Θ` lies in the 8-element $D_4$ symmetry orbit of `Θ` modulo $2\pi$. -/
theorem exists_symGroup2x2_eq_symReduce2x2 (Θ : ℝ × ℝ) :
    ∃ k : Fin 8, symReduce2x2 Θ = symGroup2x2 k Θ := (symReduce2x2_spec Θ).1
/-- `symReduce2x2 Θ` satisfies `-(π / 2) ≤ (symReduce2x2 Θ).2 ≤ (symReduce2x2 Θ).1 ≤ π / 2`. -/
theorem symReduce2x2_mem_triangle (Θ : ℝ × ℝ) : -(pi / 2) ≤ (symReduce2x2 Θ).2 ∧
    (symReduce2x2 Θ).2 ≤ (symReduce2x2 Θ).1 ∧ (symReduce2x2 Θ).1 ≤ pi / 2 := (symReduce2x2_spec Θ).2

/-- Full equilibrium-invariant square `[-π, π] × [-π, π]`. -/
noncomputable def fullSquare2x2 : Set (ℝ × ℝ) := Icc (-pi) pi ×ˢ Icc (-pi) pi
/-- Strategy-permutation reduced square `[-(π / 2), π / 2] × [-(π / 2), π / 2]`. -/
noncomputable def stratSymSquare2x2 : Set (ℝ × ℝ) :=
  Icc (-(pi / 2)) (pi / 2) ×ˢ Icc (-(pi / 2)) (pi / 2)
/-- Strategy-and-player-permutation fundamental triangle `{Θ | -(π / 2) ≤ Θ.2 ≤ Θ.1 ≤ π / 2}`. -/
noncomputable def symTriangle2x2 : Set (ℝ × ℝ) :=
  {Θ : ℝ × ℝ | -(pi / 2) ≤ Θ.2 ∧ Θ.2 ≤ Θ.1 ∧ Θ.1 ≤ pi / 2}
/-- Planar Lebesgue area of `fullSquare2x2` equals `4 * π ^ 2`. -/
theorem volume_fullSquare2x2 : volume fullSquare2x2 = ENNReal.ofReal (4 * pi ^ 2) := by
  change (volume.prod volume) fullSquare2x2 = _; rw [fullSquare2x2, Measure.prod_prod,
    Real.volume_Icc, show pi - -pi = 2 * pi by ring, ← ENNReal.ofReal_mul (by positivity),
    show 2 * pi * (2 * pi) = 4 * pi ^ 2 by ring]
private theorem volume_stratSymSquare2x2_eq :
    volume stratSymSquare2x2 = ENNReal.ofReal (pi ^ 2) := by
  change (volume.prod volume) stratSymSquare2x2 = _; rw [stratSymSquare2x2, Measure.prod_prod,
    Real.volume_Icc, show pi / 2 - -(pi / 2) = pi by ring, ← ENNReal.ofReal_mul Real.pi_pos.le, sq]
/-- Strategy permutations reduce the planar Lebesgue area of `fullSquare2x2` by a factor of `4`. -/
theorem volume_stratSymSquare2x2 : 4 * volume stratSymSquare2x2 = volume fullSquare2x2 := by
  rw [volume_stratSymSquare2x2_eq, volume_fullSquare2x2,
    show (4 : ENNReal) = ENNReal.ofReal 4 by norm_num, ← ENNReal.ofReal_mul (by positivity)]
/-- Planar Lebesgue area of `symTriangle2x2` equals `π ^ 2 / 2`. -/
theorem volume_symTriangle2x2_eq : volume symTriangle2x2 = ENNReal.ofReal (pi ^ 2 / 2) := by
  have hcT : IsClosed symTriangle2x2 := (isClosed_le continuous_const continuous_snd).inter <|
    (isClosed_le continuous_snd continuous_fst).inter (isClosed_le continuous_fst continuous_const)
  let S : Set (ℝ × ℝ) := Prod.swap ⁻¹' symTriangle2x2
  have hunion : symTriangle2x2 ∪ S = stratSymSquare2x2 := by
    ext ⟨x, y⟩; change (-(pi / 2) ≤ y ∧ y ≤ x ∧ x ≤ pi / 2) ∨ (-(pi / 2) ≤ x ∧ x ≤ y ∧ y ≤ pi / 2) ↔
      (-(pi / 2) ≤ x ∧ x ≤ pi / 2) ∧ (-(pi / 2) ≤ y ∧ y ≤ pi / 2)
    exact ⟨fun h ↦ h.elim (fun ⟨h1, h2, h3⟩ ↦ ⟨⟨by linarith, h3⟩, ⟨h1, by linarith⟩⟩)
        (fun ⟨h1, h2, h3⟩ ↦ ⟨⟨h1, by linarith⟩, ⟨by linarith, h3⟩⟩),
      fun ⟨⟨hx1, hx2⟩, ⟨hy1, hy2⟩⟩ ↦ (le_total y x).imp (⟨hy1, ·, hx2⟩) (⟨hx1, ·, hy2⟩)⟩
  have hinter : volume (symTriangle2x2 ∩ S) = 0 := by
    refine measure_mono_null (t := {Θ : ℝ × ℝ | Θ.1 = Θ.2})
      (fun ⟨_, _⟩ ⟨h1, h2⟩ ↦ le_antisymm h2.2.1 h1.2.1) ?_
    change (volume.prod volume) {Θ : ℝ × ℝ | Θ.1 = Θ.2} = 0
    rw [Measure.prod_apply (isClosed_eq continuous_fst continuous_snd).measurableSet]
    simp_rw [show ∀ x : ℝ, volume (Prod.mk x ⁻¹' {Θ : ℝ × ℝ | Θ.1 = Θ.2}) = 0 from fun x ↦
      measure_mono_null (fun _ hy ↦ hy.symm) Real.volume_singleton, lintegral_zero]
  have hswap : volume S = volume symTriangle2x2 := by
    change (volume.prod volume) S = (volume.prod volume) symTriangle2x2
    conv_rhs => rw [← Measure.prod_swap (μ := volume) (ν := volume)]
    exact (Measure.map_apply measurable_swap hcT.measurableSet).symm
  have hadd := measure_union_add_inter symTriangle2x2
    (hcT.preimage continuous_swap).measurableSet (μ := volume)
  rw [hunion, hinter, add_zero, hswap, ← two_mul, volume_stratSymSquare2x2_eq] at hadd
  have h2 : 2 * ENNReal.ofReal (pi ^ 2 / 2) = ENNReal.ofReal (pi ^ 2) := by
    rw [← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by positivity)]; ring_nf
  exact (ENNReal.mul_right_inj (by norm_num) (by norm_num)).mp (hadd.symm.trans h2.symm)
/-- Strategy and player permutations reduce the Lebesgue area of `fullSquare2x2` by `8`. -/
theorem volume_symTriangle2x2 : 8 * volume symTriangle2x2 = volume fullSquare2x2 := by
  rw [volume_symTriangle2x2_eq, volume_fullSquare2x2, ← ENNReal.ofReal_ofNat,
    ← ENNReal.ofReal_mul (by positivity)]; ring_nf

/-- Map $(\theta_1, \theta_2)$ to $((\theta_1 + \theta_2)/\pi, (\theta_1 - \theta_2)/\pi)$. -/
noncomputable def thetaToPhi (Θ : ℝ × ℝ) : ℝ × ℝ := ((Θ.1 + Θ.2) / pi, (Θ.1 - Θ.2) / pi)
/-- Inverse map from $(\phi_{\mathrm{coord}}, \phi_{\mathrm{cycle}})$ to $(\theta_1, \theta_2)$. -/
noncomputable def phiToTheta (Φ : ℝ × ℝ) : ℝ × ℝ := (pi / 2 * (Φ.1 + Φ.2), pi / 2 * (Φ.1 - Φ.2))
@[simp] theorem thetaToPhi_phiToTheta (Φ : ℝ × ℝ) : thetaToPhi (phiToTheta Φ) = Φ := by
  ext <;> simp only [thetaToPhi, phiToTheta] <;> field_simp [Real.pi_ne_zero] <;> ring
@[simp] theorem phiToTheta_thetaToPhi (Θ : ℝ × ℝ) : phiToTheta (thetaToPhi Θ) = Θ := by
  ext <;> simp only [thetaToPhi, phiToTheta] <;> field_simp [Real.pi_ne_zero] <;> ring
/-- Linear isomorphism between $(\theta_1, \theta_2)$ and `Φ = (φ_coord, φ_cycle)`. -/
noncomputable def thetaPhiEquiv : (ℝ × ℝ) ≃ₗ[ℝ] (ℝ × ℝ) :=
  { toFun := thetaToPhi, invFun := phiToTheta, left_inv := phiToTheta_thetaToPhi,
    right_inv := thetaToPhi_phiToTheta,
    map_add' := fun _ _ ↦ by ext <;> simp only [thetaToPhi, Prod.fst_add, Prod.snd_add] <;> ring,
    map_smul' := fun _ _ ↦ by
      ext <;> simp only [thetaToPhi, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, RingHom.id_apply]
        <;> ring }
@[simp] theorem thetaPhiEquiv_apply (Θ : ℝ × ℝ) : thetaPhiEquiv Θ = thetaToPhi Θ := rfl
@[simp] theorem thetaPhiEquiv_symm_apply (Φ : ℝ × ℝ) : thetaPhiEquiv.symm Φ = phiToTheta Φ := rfl
/-- Characterization of `symTriangle2x2` in `(φ_coord, φ_cycle)` coordinates. -/
theorem mem_symTriangle2x2_iff_thetaToPhi (Θ : ℝ × ℝ) :
    Θ ∈ symTriangle2x2 ↔ 0 ≤ (thetaToPhi Θ).2 ∧ (thetaToPhi Θ).2 + (thetaToPhi Θ).1 ≤ 1 ∧
      (thetaToPhi Θ).2 - (thetaToPhi Θ).1 ≤ 1 := by
  have hpi := Real.pi_pos; simp only [symTriangle2x2, Set.mem_ofPred_eq, thetaToPhi]
  rw [div_nonneg_iff, ← add_div, ← sub_div, div_le_one hpi, div_le_one hpi]
  exact ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨Or.inl ⟨by linarith, hpi.le⟩, by linarith, by linarith⟩,
    fun ⟨h0, hsum, hdiff⟩ ↦ h0.elim (fun ⟨h, _⟩ ↦ ⟨by linarith, by linarith, by linarith⟩)
      fun ⟨_, hneg⟩ ↦ by linarith⟩
/-- Player-agnostic $2\times 2$ game parameterization in terms of `Φ = (φ_coord, φ_cycle)`. -/
noncomputable def equil2x2Phi (Φ : ℝ × ℝ) : Game2x2 :=
  equil2x2 (pi / 2 * (Φ.1 + Φ.2)) (pi / 2 * (Φ.1 - Φ.2))
@[simp] theorem equil2x2Phi_thetaToPhi (θ₁ θ₂ : ℝ) :
    equil2x2Phi (thetaToPhi (θ₁, θ₂)) = equil2x2 θ₁ θ₂ := by
  change equil2x2 (phiToTheta (thetaToPhi (θ₁, θ₂))).1 (phiToTheta (thetaToPhi (θ₁, θ₂))).2 = _
  rw [phiToTheta_thetaToPhi]

/-- Equilibrium-symmetric $2\times 2$ distance metric minimizing `dist2x2 p` over `symGroup2x2`. -/
noncomputable def symDist2x2 (p : ℝ) (ΘA ΘB : ℝ × ℝ) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty (fun k : Fin 8 ↦ dist2x2 p (symGroup2x2 k ΘA) ΘB)
private theorem symGroup2x2_mem_fullSquare2x2 (k : Fin 8) (Θ : ℝ × ℝ) :
    symGroup2x2 k Θ ∈ fullSquare2x2 :=
  ⟨⟨(symGroup2x2_mem_Ioc k Θ).1.1.le, (symGroup2x2_mem_Ioc k Θ).1.2⟩,
   ⟨(symGroup2x2_mem_Ioc k Θ).2.1.le, (symGroup2x2_mem_Ioc k Θ).2.2⟩⟩
private theorem dist2x2_symGroup2x2_both (p : ℝ) (k : Fin 8) {ΘA ΘB : ℝ × ℝ}
    (hA : ΘA ∈ fullSquare2x2) (hB : ΘB ∈ fullSquare2x2) :
    dist2x2 p (symGroup2x2 k ΘA) (symGroup2x2 k ΘB) = dist2x2 p ΘA ΘB := by
  have hkA := symGroup2x2_mem_fullSquare2x2 k ΘA; have hkB := symGroup2x2_mem_fullSquare2x2 k ΘB
  have hcd {x y : ℝ} (hx : x ∈ Icc (-pi) pi) (hy : y ∈ Icc (-pi) pi) :
      circleDist x y = arccos (cos (x - y)) := by
    simp only [arccos_cos_eq_min_abs (abs_sub_le_two_pi_of_mem_Icc hx hy), circleDist, sub_zero]
  have hcos (u v : ℝ) : cos (wrapIocPi u - wrapIocPi v) = cos (u - v) := by
    rw [wrapIocPi, wrapIocPi, toIocMod, toIocMod, zsmul_eq_mul, zsmul_eq_mul,
      show u - (toIocDiv Real.two_pi_pos (-pi) u : ℝ) * (2 * pi) -
        (v - (toIocDiv Real.two_pi_pos (-pi) v : ℝ) * (2 * pi)) = (u - v) +
        (toIocDiv Real.two_pi_pos (-pi) v - toIocDiv Real.two_pi_pos (-pi) u : ℤ) * (2 * pi) by
        push_cast; ring, Real.cos_add_int_mul_two_pi]
  have hadd (u v : ℝ) : u + pi - (v + pi) = u - v := by ring
  have hneg (u v : ℝ) : cos (-u - -v) = cos (u - v) := by rw [← Real.cos_neg, neg_sub]; ring_nf
  rw [dist2x2, dist2x2, hcd hkA.1 hkB.1, hcd hkA.2 hkB.2, hcd hA.1 hB.1, hcd hA.2 hB.2]
  (rcases fin8_cases k with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;>
    simp only [symGroup2x2, symRaw2x2, wrapPairIocPi, symPerm1, symPerm2, symSwapPlayers,
      hcos, hadd, hneg] <;> ac_rfl
/-- Nonnegativity of `symDist2x2 p ΘA ΘB` for `ΘB ∈ fullSquare2x2`. -/
theorem symDist2x2_nonneg (p : ℝ) (ΘA : ℝ × ℝ) {ΘB : ℝ × ℝ} (hB : ΘB ∈ fullSquare2x2) :
    0 ≤ symDist2x2 p ΘA ΘB := by
  rw [symDist2x2, Finset.le_inf'_iff]; intro k _; have hk := symGroup2x2_mem_fullSquare2x2 k ΘA
  have := circleDist_nonneg_of_mem_Icc hk.1 hB.1; have := circleDist_nonneg_of_mem_Icc hk.2 hB.2
  rw [dist2x2]; positivity
private theorem symGroup2x2_inv (k : Fin 8) (Y : ℝ × ℝ) :
    symGroup2x2 (![0, 1, 2, 3, 4, 6, 5, 7] k) (symGroup2x2 k Y) = wrapPairIocPi Y := by
  have hmul := (by decide : ∀ i : Fin 8, symMul (![0, 1, 2, 3, 4, 6, 5, 7] i) i = 0) k
  rw [symGroup2x2_mul, hmul]; rfl
/-- Invariance of `symDist2x2` under all 8 symmetries of `symGroup2x2` on the left. -/
theorem symDist2x2_symGroup2x2_left (p : ℝ) (j : Fin 8) (ΘA ΘB : ℝ × ℝ) :
    symDist2x2 p (symGroup2x2 j ΘA) ΘB = symDist2x2 p ΘA ΘB := by
  have hle (X : ℝ × ℝ) (i : Fin 8) : symDist2x2 p X ΘB ≤ symDist2x2 p (symGroup2x2 i X) ΘB := by
    nth_rw 2 [symDist2x2]; rw [Finset.le_inf'_iff]; intro k _
    rw [symGroup2x2_mul, symDist2x2]; exact Finset.inf'_le _ (Finset.mem_univ (symMul k i))
  have h0 : symDist2x2 p (wrapPairIocPi ΘA) ΘB = symDist2x2 p ΘA ΘB := by
    simp only [symDist2x2, symGroup2x2_wrapPairIocPi]
  exact le_antisymm
    (by rw [← h0, ← symGroup2x2_inv j ΘA]; exact hle _ (![0, 1, 2, 3, 4, 6, 5, 7] j)) (hle ΘA j)
/-- Symmetry of `symDist2x2` on `fullSquare2x2`. -/
theorem symDist2x2_comm (p : ℝ) {ΘA ΘB : ℝ × ℝ}
    (hA : ΘA ∈ fullSquare2x2) (hB : ΘB ∈ fullSquare2x2) :
    symDist2x2 p ΘA ΘB = symDist2x2 p ΘB ΘA := by
  have hle {X Y : ℝ × ℝ} (hX : X ∈ fullSquare2x2) (hY : Y ∈ fullSquare2x2) :
      symDist2x2 p X Y ≤ symDist2x2 p Y X := by
    nth_rw 2 [symDist2x2]; rw [Finset.le_inf'_iff]; intro k _
    let ik : Fin 8 := ![0, 1, 2, 3, 4, 6, 5, 7] k; have hm := symGroup2x2_mem_Ioc ik X
    have hs : symGroup2x2 0 (symGroup2x2 ik X) = symGroup2x2 ik X :=
      Prod.ext (wrapIocPi_eq_self hm.1) (wrapIocPi_eq_self hm.2)
    refine (Finset.inf'_le _ (Finset.mem_univ ik)).trans (le_of_eq ?_)
    rw [show dist2x2 p (symGroup2x2 ik X) Y = dist2x2 p Y (symGroup2x2 ik X) by
      simp only [dist2x2, circleDist, abs_sub_comm],
      ← dist2x2_symGroup2x2_both p 0 hY (symGroup2x2_mem_fullSquare2x2 ik X), hs,
      show symGroup2x2 0 Y = wrapPairIocPi Y from rfl, ← symGroup2x2_inv k Y,
      dist2x2_symGroup2x2_both p ik (symGroup2x2_mem_fullSquare2x2 k Y) hX]
  exact le_antisymm (hle hA hB) (hle hB hA)
/-- Invariance of `symDist2x2` under all 8 symmetries of `symGroup2x2` on the right. -/
theorem symDist2x2_symGroup2x2_right (p : ℝ) (j : Fin 8) {ΘA ΘB : ℝ × ℝ}
    (hA : ΘA ∈ fullSquare2x2) (hB : ΘB ∈ fullSquare2x2) :
    symDist2x2 p ΘA (symGroup2x2 j ΘB) = symDist2x2 p ΘA ΘB := by
  rw [symDist2x2_comm p hA (symGroup2x2_mem_fullSquare2x2 j ΘB),
    symDist2x2_symGroup2x2_left, symDist2x2_comm p hB hA]
private theorem symDist2x2_triangle_of_dist2x2 {p : ℝ}
    (hd : ∀ {U V W : ℝ × ℝ}, U ∈ fullSquare2x2 → V ∈ fullSquare2x2 → W ∈ fullSquare2x2 →
      dist2x2 p U W ≤ dist2x2 p U V + dist2x2 p V W)
    (ΘA : ℝ × ℝ) {ΘB ΘC : ℝ × ℝ} (hB : ΘB ∈ fullSquare2x2) (hC : ΘC ∈ fullSquare2x2) :
    symDist2x2 p ΘA ΘC ≤ symDist2x2 p ΘA ΘB + symDist2x2 p ΘB ΘC := by
  obtain ⟨j, _, hj⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
    (fun k : Fin 8 ↦ dist2x2 p (symGroup2x2 k ΘA) ΘB)
  obtain ⟨k, _, hk⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
    (fun k : Fin 8 ↦ dist2x2 p (symGroup2x2 k ΘB) ΘC)
  rw [show symDist2x2 p ΘA ΘB = _ from hj, show symDist2x2 p ΘB ΘC = _ from hk,
    ← dist2x2_symGroup2x2_both p k (symGroup2x2_mem_fullSquare2x2 j ΘA) hB, symGroup2x2_mul]
  exact (Finset.inf'_le _ (Finset.mem_univ (symMul k j))).trans
    (hd (symGroup2x2_mem_fullSquare2x2 _ ΘA) (symGroup2x2_mem_fullSquare2x2 k ΘB) hC)
/-- Triangle inequality for `symDist2x2 1` on `fullSquare2x2`. -/
theorem symDist2x2_one_triangle (ΘA : ℝ × ℝ) {ΘB ΘC : ℝ × ℝ}
    (hB : ΘB ∈ fullSquare2x2) (hC : ΘC ∈ fullSquare2x2) :
    symDist2x2 1 ΘA ΘC ≤ symDist2x2 1 ΘA ΘB + symDist2x2 1 ΘB ΘC :=
  symDist2x2_triangle_of_dist2x2 (fun hU hV hW ↦ by
    have htri {x y z : ℝ} (hx : x ∈ Icc (-pi) pi) (hy : y ∈ Icc (-pi) pi) (hz : z ∈ Icc (-pi) pi) :
        circleDist x z ≤ circleDist x y + circleDist y z := by
      have ez {a b} := equilPlayerDist_equil2x2_zero (θ₁A := a) (θ₁B := b) (θ₂A := 0) (θ₂B := 0)
      rw [← ez (abs_sub_le_two_pi_of_mem_Icc hx hz), ← ez (abs_sub_le_two_pi_of_mem_Icc hx hy),
        ← ez (abs_sub_le_two_pi_of_mem_Icc hy hz)]
      exact equilPlayerDist_triangle (equil2x2 x 0) (equil2x2 y 0) (equil2x2 z 0) 0
    simp only [dist2x2, div_one, Real.rpow_one]
    linarith [htri hU.1 hV.1 hW.1, htri hU.2 hV.2 hW.2]) ΘA hB hC
/-- Triangle inequality for `symDist2x2 2` on `fullSquare2x2`. -/
theorem symDist2x2_two_triangle (ΘA : ℝ × ℝ) {ΘB ΘC : ℝ × ℝ}
    (hB : ΘB ∈ fullSquare2x2) (hC : ΘC ∈ fullSquare2x2) :
    symDist2x2 2 ΘA ΘC ≤ symDist2x2 2 ΘA ΘB + symDist2x2 2 ΘB ΘC :=
  symDist2x2_triangle_of_dist2x2 (fun hU hV hW ↦ by
    rw [← equilGameDist_equil2x2_eq_dist2x2 hU hW, ← equilGameDist_equil2x2_eq_dist2x2 hU hV,
      ← equilGameDist_equil2x2_eq_dist2x2 hV hW]; exact equilGameDist_triangle _ _ _) ΘA hB hC

end Papers.arxiv_2304_09978

end
