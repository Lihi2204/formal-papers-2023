module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anton Baranov, Andrei Lishanskii, Dimitris
   Papathanasiou, "Hypercyclic shifts on lattice graphs", arXiv:2312.13934v1,
   https://arxiv.org/abs/2312.13934v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_13934.LatticeIterates

import PaperLib.Dynamics.LinearDynamics.Chaos.Hypercyclicity
import PaperLib.Dynamics.LinearDynamics.Chaos.UltraHypercyclicity
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.Instances.Matrix
import TauCeti.Analysis.Normed.Lp.Basic

/-!
# Generalized Shifts: Weak Mixing, Hypercyclicity, and Mixing Equivalences

This module formalizes the bilateral generalized shift $B_T((x_k)_{k \in \mathbb{Z}}) =
(T x_{k+1})_{k \in \mathbb{Z}}$ on $\ell^p(\mathbb{Z}, X)$ ($1 \le p < \infty$) and
$c_0(\mathbb{Z}, X)$ and proves the Menet–Papathanasiou characterizations under standard Lean
axioms (`arXiv:2312.13934v1`, Section 5): $B_T$ is weakly mixing iff $T$ is weakly mixing (and,
for separable Banach spaces $X$, hypercyclic iff weakly mixing iff $T$ is weakly mixing, `[mp]`
Corollary 2.8) and $B_T$ is mixing iff $T$ is mixing (`[mp]` Corollary 3.2).

## Main declarations

- **Bilateral generalized shifts**: `Papers.arxiv_2312_13934.generalizedShiftLp`,
  `Papers.arxiv_2312_13934.generalizedShiftC0`, `generalizedShiftLp_pow_apply`,
  `generalizedShiftC0_pow_apply`.
- **Weak mixing & hypercyclicity of generalized shifts (`[mp]`, Corollary 2.8)**:
  `Papers.arxiv_2312_13934.isTopologicallyWeaklyMixing_generalizedShiftLp`,
  `Papers.arxiv_2312_13934.isTopologicallyWeaklyMixing_generalizedShiftLp_iff`,
  `Papers.arxiv_2312_13934.isHypercyclic_generalizedShiftLp_iff_isTopologicallyWeaklyMixing`,
  `Papers.arxiv_2312_13934.isHypercyclic_generalizedShiftLp_tfae`,
  `Papers.arxiv_2312_13934.isTopologicallyWeaklyMixing_generalizedShiftC0`,
  `Papers.arxiv_2312_13934.isTopologicallyWeaklyMixing_generalizedShiftC0_iff`,
  `Papers.arxiv_2312_13934.isHypercyclic_generalizedShiftC0_iff_isTopologicallyWeaklyMixing`,
  `Papers.arxiv_2312_13934.isHypercyclic_generalizedShiftC0_tfae`.
- **Topological mixing of generalized shifts (`[mp]`, Corollary 3.2)**:
  `Papers.arxiv_2312_13934.isTopologicallyMixing_generalizedShiftLp`,
  `Papers.arxiv_2312_13934.isTopologicallyMixing_generalizedShiftLp_iff`,
  `Papers.arxiv_2312_13934.isTopologicallyMixing_generalizedShiftC0`,
  `Papers.arxiv_2312_13934.isTopologicallyMixing_generalizedShiftC0_iff`.
## Source correspondence

Corresponds to `main.tex` (`arXiv:2312.13934v1`, Section 5,
lines 882–900), proving directly under standard Lean axioms the generalized-shift
hypercyclicity/weak-mixing equivalence (`[mp]`, Corollary 2.8) and mixing equivalence (`[mp]`,
Corollary 3.2). Salas's theorem (`I + B_0`) lives in `SalasShift.lean`.

## Formalization Notes

None.
-/

public section

open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2312_13934

/-! ### 1. Bilateral generalized shifts on $\ell^p(\mathbb{Z}, X)$ and $c_0(\mathbb{Z}, X)$ -/

section GeneralizedShiftDefs
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]

private lemma sum_generalizedShiftLp_rpow_le {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 0 < p.toReal)
    (T : X →L[ℂ] X) (x : lp (fun _ : ℤ ↦ X) p) (s : Finset ℤ) :
    ∑ k ∈ s, ‖T (x (k + 1))‖ ^ p.toReal ≤ (‖T‖ * ‖x‖) ^ p.toReal := by
  calc ∑ k ∈ s, ‖T (x (k + 1))‖ ^ p.toReal
      ≤ ∑ k ∈ s, (‖T‖ * ‖x (k + 1)‖) ^ p.toReal := Finset.sum_le_sum fun k _ ↦
        Real.rpow_le_rpow (norm_nonneg _) (T.le_opNorm (x (k + 1))) hp.le
    _ = ‖T‖ ^ p.toReal * ∑ m ∈ s.map (Equiv.addRight (1 : ℤ)).toEmbedding, ‖x m‖ ^ p.toReal := by
        rw [Finset.mul_sum, Finset.sum_map]
        exact Finset.sum_congr rfl fun _ _ ↦ Real.mul_rpow (norm_nonneg T) (norm_nonneg _)
    _ ≤ ‖T‖ ^ p.toReal * ‖x‖ ^ p.toReal := mul_le_mul_of_nonneg_left
        (lp.sum_rpow_le_norm_rpow hp x _) (Real.rpow_nonneg (norm_nonneg T) _)
    _ = (‖T‖ * ‖x‖) ^ p.toReal := (Real.mul_rpow (norm_nonneg T) (norm_nonneg x)).symm

private lemma memℓp_generalizedShiftAux {p : ℝ≥0∞} [Fact (1 ≤ p)] (T : X →L[ℂ] X)
    (x : lp (fun _ : ℤ ↦ X) p) : Memℓp (fun k : ℤ ↦ T (x (k + 1))) p := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le Fact.out).ne'
  rcases eq_or_ne p ⊤ with rfl | hp_top
  · refine memℓp_infty ⟨‖T‖ * ‖x‖, ?_⟩; rintro _ ⟨k, rfl⟩
    exact (T.le_opNorm (x (k + 1))).trans
      (mul_le_mul_of_nonneg_left (lp.norm_apply_le_norm hp0 x (k + 1)) (norm_nonneg T))
  · exact memℓp_gen' (sum_generalizedShiftLp_rpow_le (ENNReal.toReal_pos hp0 hp_top) T x)

private lemma norm_generalizedShiftLp_raw_le {p : ℝ≥0∞} [Fact (1 ≤ p)] (T : X →L[ℂ] X)
    (x : lp (fun _ : ℤ ↦ X) p) :
    ‖(⟨fun k : ℤ ↦ T (x (k + 1)), memℓp_generalizedShiftAux T x⟩ : lp (fun _ : ℤ ↦ X) p)‖ ≤
      ‖T‖ * ‖x‖ := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le Fact.out).ne'
  rcases eq_or_ne p ⊤ with rfl | hp_top
  · refine lp.norm_le_of_forall_le (mul_nonneg (norm_nonneg T) (norm_nonneg x)) fun k ↦
      (T.le_opNorm (x (k + 1))).trans
        (mul_le_mul_of_nonneg_left (lp.norm_apply_le_norm hp0 x (k + 1)) (norm_nonneg T))
  · exact lp.norm_le_of_forall_sum_le (ENNReal.toReal_pos hp0 hp_top)
      (mul_nonneg (norm_nonneg T) (norm_nonneg x))
      (sum_generalizedShiftLp_rpow_le (ENNReal.toReal_pos hp0 hp_top) T x)

/-- The bilateral generalized shift `(B_T x)_k = T (x_{k+1})` on `lp (fun _ : ℤ ↦ X) p`. -/
noncomputable def generalizedShiftLp (p : ℝ≥0∞) [Fact (1 ≤ p)] (T : X →L[ℂ] X) :
    lp (fun _ : ℤ ↦ X) p →L[ℂ] lp (fun _ : ℤ ↦ X) p :=
  LinearMap.mkContinuous
    { toFun := fun x ↦ ⟨fun k : ℤ ↦ T (x (k + 1)), memℓp_generalizedShiftAux T x⟩
      map_add' := fun x y ↦ lp.ext (funext fun k ↦ map_add T (x (k + 1)) (y (k + 1)))
      map_smul' := fun c x ↦ lp.ext (funext fun k ↦ map_smul T c (x (k + 1))) }
    ‖T‖ (norm_generalizedShiftLp_raw_le T)

@[simp, grind =] lemma generalizedShiftLp_apply (p : ℝ≥0∞) [Fact (1 ≤ p)] (T : X →L[ℂ] X)
    (x : lp (fun _ : ℤ ↦ X) p) (k : ℤ) : generalizedShiftLp p T x k = T (x (k + 1)) := by rfl

/-- Operator-norm bound `‖generalizedShiftLp p T‖ ≤ ‖T‖`. -/
theorem norm_generalizedShiftLp_le (p : ℝ≥0∞) [Fact (1 ≤ p)] (T : X →L[ℂ] X) :
    ‖generalizedShiftLp p T‖ ≤ ‖T‖ :=
  LinearMap.mkContinuous_norm_le _ (norm_nonneg T) (norm_generalizedShiftLp_raw_le T)

/-- Iterate formula `((generalizedShiftLp p T) ^ n) x k = (T ^ n) (x (k + n))`. -/
@[simp] theorem generalizedShiftLp_pow_apply (p : ℝ≥0∞) [Fact (1 ≤ p)] (T : X →L[ℂ] X)
    (n : ℕ) (x : lp (fun _ : ℤ ↦ X) p) (k : ℤ) :
    ((generalizedShiftLp p T) ^ n) x k = (T ^ n) (x (k + (n : ℤ))) := by
  induction n generalizing k with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', mul_apply_eq_comp, generalizedShiftLp_apply, ih (k + 1),
      pow_succ', mul_apply_eq_comp]
    rw [show k + 1 + (n : ℤ) = k + ((n + 1 : ℕ) : ℤ) by push_cast; ring]

/-- Action of `(generalizedShiftLp p T) ^ n` on `lp.single p m w`. -/
theorem generalizedShiftLp_pow_single (p : ℝ≥0∞) [Fact (1 ≤ p)] (T : X →L[ℂ] X)
    (n : ℕ) (m : ℤ) (w : X) :
    ((generalizedShiftLp p T) ^ n) (lp.single p m w) =
      lp.single p (m - (n : ℤ)) ((T ^ n) w) := by
  refine lp.ext (funext fun k ↦ ?_)
  rw [generalizedShiftLp_pow_apply]
  by_cases hkm : k = m - (n : ℤ)
  · subst hkm; rw [sub_add_cancel, lp.single_apply_self, lp.single_apply_self]
  · have hkn : k + (n : ℤ) ≠ m := fun h ↦ hkm (eq_sub_of_add_eq h)
    rw [lp.single_apply_ne (E := fun _ : ℤ ↦ X) p m w hkn,
      lp.single_apply_ne (E := fun _ : ℤ ↦ X) p (m - (n : ℤ)) ((T ^ n) w) hkm, map_zero]

private lemma tendsto_generalizedShiftC0_aux (T : X →L[ℂ] X)
    (x : C0DirectSum ℂ (fun _ : ℤ ↦ X)) :
    Filter.Tendsto (fun k : ℤ ↦ ‖T (x (k + 1))‖) Filter.cofinite (nhds 0) := by
  have hx := x.tendsto_norm_cofinite.comp (Equiv.addRight (1 : ℤ)).injective.tendsto_cofinite
  exact squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ T.le_opNorm (x (k + 1)))
    (by simpa only [Function.comp_apply, Equiv.coe_addRight, mul_zero] using hx.const_mul ‖T‖)

/-- The bilateral generalized shift `(B_T x)_k = T (x_{k+1})` on `C0DirectSum ℂ (fun _ : ℤ ↦ X)`. -/
noncomputable def generalizedShiftC0 (T : X →L[ℂ] X) :
    C0DirectSum ℂ (fun _ : ℤ ↦ X) →L[ℂ] C0DirectSum ℂ (fun _ : ℤ ↦ X) :=
  LinearMap.mkContinuous
    { toFun := fun x ↦ C0DirectSum.mk (fun k : ℤ ↦ T (x (k + 1)))
        (tendsto_generalizedShiftC0_aux T x)
      map_add' := fun x y ↦ by ext k; exact map_add T (x (k + 1)) (y (k + 1))
      map_smul' := fun c x ↦ by ext k; exact map_smul T c (x (k + 1)) }
    ‖T‖ fun x ↦ (C0DirectSum.norm_le_iff (mul_nonneg (norm_nonneg T) (norm_nonneg x))).mpr fun k ↦
      (T.le_opNorm (x (k + 1))).trans
        (mul_le_mul_of_nonneg_left (C0DirectSum.norm_apply_le_norm x (k + 1)) (norm_nonneg T))

@[simp, grind =] lemma generalizedShiftC0_apply (T : X →L[ℂ] X)
    (x : C0DirectSum ℂ (fun _ : ℤ ↦ X)) (k : ℤ) : generalizedShiftC0 T x k = T (x (k + 1)) := by
  rfl

/-- Operator-norm bound `‖generalizedShiftC0 T‖ ≤ ‖T‖`. -/
theorem norm_generalizedShiftC0_le (T : X →L[ℂ] X) : ‖generalizedShiftC0 T‖ ≤ ‖T‖ :=
  LinearMap.mkContinuous_norm_le _ (norm_nonneg T) _

/-- Iterate formula `((generalizedShiftC0 T) ^ n) x k = (T ^ n) (x (k + n))`. -/
@[simp] theorem generalizedShiftC0_pow_apply (T : X →L[ℂ] X)
    (n : ℕ) (x : C0DirectSum ℂ (fun _ : ℤ ↦ X)) (k : ℤ) :
    ((generalizedShiftC0 T) ^ n) x k = (T ^ n) (x (k + (n : ℤ))) := by
  induction n generalizing k with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', mul_apply_eq_comp, generalizedShiftC0_apply, ih (k + 1),
      pow_succ', mul_apply_eq_comp]
    rw [show k + 1 + (n : ℤ) = k + ((n + 1 : ℕ) : ℤ) by push_cast; ring]

/-- Action of `(generalizedShiftC0 T) ^ n` on `C0DirectSum.single m w`. -/
theorem generalizedShiftC0_pow_single (T : X →L[ℂ] X) (n : ℕ) (m : ℤ) (w : X) :
    ((generalizedShiftC0 T) ^ n) (C0DirectSum.single (𝕜 := ℂ) m w) =
      C0DirectSum.single (𝕜 := ℂ) (m - (n : ℤ)) ((T ^ n) w) := by
  ext k; rw [generalizedShiftC0_pow_apply]
  by_cases hkm : k = m - (n : ℤ)
  · subst hkm; rw [sub_add_cancel, C0DirectSum.single_eq_same, C0DirectSum.single_eq_same]
  · rw [C0DirectSum.single_eq_of_ne (by omega), C0DirectSum.single_eq_of_ne hkm, map_zero]

end GeneralizedShiftDefs

/-! ### 2. Topological mixing of generalized shifts (`[mp]`, Corollary 3.2) -/

section GeneralizedShiftMixing
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]

private lemma open_ball_pair_min {W : Type*} [PseudoMetricSpace W]
    {U V : Set W} (hU : IsOpen U) {u₀ : W} (hu₀ : u₀ ∈ U)
    (hV : IsOpen V) {v₀ : W} (hv₀ : v₀ ∈ V) :
    ∃ ε₁ ε₂ : ℝ, 0 < ε₁ ∧ 0 < ε₂ ∧ Metric.ball u₀ ε₁ ⊆ U ∧ Metric.ball v₀ ε₂ ⊆ V := by
  obtain ⟨ε₁, hε₁, hballU⟩ := Metric.isOpen_iff.mp hU u₀ hu₀
  obtain ⟨ε₂, hε₂, hballV⟩ := Metric.isOpen_iff.mp hV v₀ hv₀
  exact ⟨ε₁, ε₂, hε₁, hε₂, hballU, hballV⟩

private lemma mem_Icc_of_subset_sup_natAbs {S : Finset ℤ} {M : ℕ}
    (hM : S.sup Int.natAbs ≤ M) {k : ℤ} (hk : k ∈ S) :
    k ∈ Finset.Icc (-(M : ℤ)) (M : ℤ) := by
  have hle : k.natAbs ≤ M := (Finset.le_sup (f := Int.natAbs) hk).trans hM
  rw [Finset.mem_Icc]; omega

private theorem isTopologicallyMixing_of_shift_decomp {Z : Type*}
    [NormedAddCommGroup Z] [NormedSpace ℂ Z]
    {T : X →L[ℂ] X} {B : Z →L[ℂ] Z} (eval : Z → ℤ → X) (ι : ℤ → X →L[ℂ] Z)
    (hsum : ∀ z : Z, HasSum (fun k : ℤ ↦ ι k (eval z k)) z)
    (hnorm : ∀ (k : ℤ) (w : X), ‖ι k w‖ ≤ ‖w‖)
    (hpow : ∀ (n : ℕ) (m : ℤ) (w : X), (B ^ n) (ι m w) = ι (m - (n : ℤ)) ((T ^ n) w))
    (hT : Dynamics.IsTopologicallyMixing ⇑T) :
    Dynamics.IsTopologicallyMixing ⇑B := by
  rw [Dynamics.isTopologicallyMixing_clm_iff] at hT ⊢
  intro U V hU ⟨u₀, hu₀⟩ hV ⟨v₀, hv₀⟩
  obtain ⟨ε₁, ε₂, hε₁, hε₂, hballU, hballV⟩ := open_ball_pair_min hU hu₀ hV hv₀
  let ε : ℝ := min ε₁ ε₂
  have hε : 0 < ε := lt_min hε₁ hε₂
  obtain ⟨S₁, hS₁⟩ := Metric.tendsto_atTop.mp (hsum u₀) (ε / 2) (half_pos hε)
  obtain ⟨S₂, hS₂⟩ := Metric.tendsto_atTop.mp (hsum v₀) (ε / 2) (half_pos hε)
  let M : ℕ := (S₁ ∪ S₂).sup Int.natAbs
  let I : Finset ℤ := Finset.Icc (-(M : ℤ)) (M : ℤ)
  have hI_ne : I.Nonempty := ⟨0, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩
  let u₁ : Z := ∑ k ∈ I, ι k (eval u₀ k)
  let v₁ : Z := ∑ k ∈ I, ι k (eval v₀ k)
  have hu₁ : dist u₁ u₀ < ε / 2 := hS₁ I fun k hk ↦
    mem_Icc_of_subset_sup_natAbs le_rfl (Finset.mem_union_left S₂ hk)
  have hv₁ : dist v₁ v₀ < ε / 2 := hS₂ I fun k hk ↦
    mem_Icc_of_subset_sup_natAbs le_rfl (Finset.mem_union_right S₁ hk)
  have hcard_pos : (0 : ℝ) < (I.card : ℝ) := Nat.cast_pos.mpr hI_ne.card_pos
  let δ : ℝ := (ε / 2) / (2 * (I.card : ℝ))
  have hδ : 0 < δ := div_pos (half_pos hε) (mul_pos two_pos hcard_pos)
  have hmix₁ : ∀ k : ℤ, ∃ N : ℕ, ∀ n ≥ N,
      ∃ x ∈ Metric.ball (eval u₀ k) δ, (T ^ n) x ∈ Metric.ball (0 : X) δ := fun k ↦ by
    obtain ⟨N, hN⟩ := hT _ _ Metric.isOpen_ball (Metric.nonempty_ball.mpr hδ)
      Metric.isOpen_ball (Metric.nonempty_ball.mpr hδ)
    exact ⟨N, fun n hn ↦ let ⟨_, ⟨x, hx, rfl⟩, hTx⟩ := hN n hn; ⟨x, hx, hTx⟩⟩
  have hmix₂ : ∀ k : ℤ, ∃ N : ℕ, ∀ n ≥ N,
      ∃ y ∈ Metric.ball (0 : X) δ, (T ^ n) y ∈ Metric.ball (eval v₀ k) δ := fun k ↦ by
    obtain ⟨N, hN⟩ := hT _ _ Metric.isOpen_ball (Metric.nonempty_ball.mpr hδ)
      Metric.isOpen_ball (Metric.nonempty_ball.mpr hδ)
    exact ⟨N, fun n hn ↦ let ⟨_, ⟨y, hy, rfl⟩, hTy⟩ := hN n hn; ⟨y, hy, hTy⟩⟩
  choose N₁ hN₁ using hmix₁
  choose N₂ hN₂ using hmix₂
  refine ⟨max (2 * M + 1) (I.sup fun k ↦ max (N₁ k) (N₂ k)), fun n hn ↦ ?_⟩
  have hn_sup : I.sup (fun k ↦ max (N₁ k) (N₂ k)) ≤ n := (le_max_right _ _).trans hn
  have hx_ex : ∀ k ∈ I, ∃ x : X, ‖x - eval u₀ k‖ < δ ∧ ‖(T ^ n) x‖ < δ := fun k hk ↦ by
    obtain ⟨x, hx₁, hx₂⟩ := hN₁ k n ((le_max_left _ _).trans ((Finset.le_sup hk).trans hn_sup))
    exact ⟨x, by simpa [dist_eq_norm] using hx₁, by simpa [dist_eq_norm] using hx₂⟩
  have hy_ex : ∀ k ∈ I, ∃ y : X, ‖y‖ < δ ∧ ‖(T ^ n) y - eval v₀ k‖ < δ := fun k hk ↦ by
    obtain ⟨y, hy₁, hy₂⟩ := hN₂ k n ((le_max_right _ _).trans ((Finset.le_sup hk).trans hn_sup))
    exact ⟨y, by simpa [dist_eq_norm] using hy₁, by simpa [dist_eq_norm] using hy₂⟩
  choose xFun hxFun using fun k : I ↦ hx_ex k.1 k.2
  choose yFun hyFun using fun k : I ↦ hy_ex k.1 k.2
  let z : Z := (∑ k ∈ I.attach, ι k.1 (xFun k)) + (∑ k ∈ I.attach, ι (k.1 + (n : ℤ)) (yFun k))
  have hIatt_ne : I.attach.Nonempty := Finset.attach_nonempty_iff.mpr hI_ne
  have hsum_δ : (∑ _k ∈ I.attach, δ) + (∑ _k ∈ I.attach, δ) = ε / 2 := by
    simp only [Finset.sum_const, nsmul_eq_mul, Finset.card_attach, δ]
    have hne : (I.card : ℝ) ≠ 0 := hcard_pos.ne'
    field_simp [hne]; ring
  have hz_u₁ : dist z u₁ < ε / 2 := by
    rw [dist_eq_norm, show u₁ = ∑ k ∈ I.attach, ι k.1 (eval u₀ k.1) from
        (Finset.sum_attach I _).symm,
      show z - ∑ k ∈ I.attach, ι k.1 (eval u₀ k.1) =
        (∑ k ∈ I.attach, ι k.1 (xFun k - eval u₀ k.1)) +
          (∑ k ∈ I.attach, ι (k.1 + (n : ℤ)) (yFun k)) by
        simp only [z, add_sub_right_comm, ← Finset.sum_sub_distrib, map_sub]]
    exact ((norm_add_le _ _).trans (add_le_add (norm_sum_le _ _) (norm_sum_le _ _))).trans_lt <|
      ((add_le_add (Finset.sum_le_sum fun _ _ ↦ hnorm _ _)
          (Finset.sum_le_sum fun _ _ ↦ hnorm _ _)).trans_lt
        (add_lt_add (Finset.sum_lt_sum_of_nonempty hIatt_ne fun k _ ↦ (hxFun k).1)
          (Finset.sum_lt_sum_of_nonempty hIatt_ne fun k _ ↦ (hyFun k).1))).trans_eq hsum_δ
  have hBz_v₁ : dist ((B ^ n) z) v₁ < ε / 2 := by
    have hBz : (B ^ n) z = (∑ k ∈ I.attach, ι (k.1 - (n : ℤ)) ((T ^ n) (xFun k))) +
        (∑ k ∈ I.attach, ι k.1 ((T ^ n) (yFun k))) := by
      simp only [z, map_add, map_sum, hpow, add_sub_cancel_right]
    rw [dist_eq_norm, hBz, show v₁ = ∑ k ∈ I.attach, ι k.1 (eval v₀ k.1) from
        (Finset.sum_attach I _).symm,
      show (∑ k ∈ I.attach, ι (k.1 - (n : ℤ)) ((T ^ n) (xFun k))) +
          (∑ k ∈ I.attach, ι k.1 ((T ^ n) (yFun k))) -
          (∑ k ∈ I.attach, ι k.1 (eval v₀ k.1)) =
        (∑ k ∈ I.attach, ι (k.1 - (n : ℤ)) ((T ^ n) (xFun k))) +
          (∑ k ∈ I.attach, ι k.1 ((T ^ n) (yFun k) - eval v₀ k.1)) by
        rw [add_sub_assoc, ← Finset.sum_sub_distrib]; simp only [map_sub]]
    exact ((norm_add_le _ _).trans (add_le_add (norm_sum_le _ _) (norm_sum_le _ _))).trans_lt <|
      ((add_le_add (Finset.sum_le_sum fun _ _ ↦ hnorm _ _)
          (Finset.sum_le_sum fun _ _ ↦ hnorm _ _)).trans_lt
        (add_lt_add (Finset.sum_lt_sum_of_nonempty hIatt_ne fun k _ ↦ (hxFun k).2)
          (Finset.sum_lt_sum_of_nonempty hIatt_ne fun k _ ↦ (hyFun k).2))).trans_eq hsum_δ
  refine ⟨(B ^ n) z, ⟨z, hballU (Metric.mem_ball.mpr ?_), rfl⟩, hballV (Metric.mem_ball.mpr ?_)⟩
  · exact (dist_triangle z u₁ u₀).trans_lt ((add_lt_add hz_u₁ hu₁).trans_le (by
      rw [add_halves]; exact min_le_left ε₁ ε₂))
  · exact (dist_triangle ((B ^ n) z) v₁ v₀).trans_lt ((add_lt_add hBz_v₁ hv₁).trans_le (by
      rw [add_halves]; exact min_le_right ε₁ ε₂))

private theorem isTopologicallyMixing_base_of_shift {Z : Type*}
    [NormedAddCommGroup Z] [NormedSpace ℂ Z]
    {T : X →L[ℂ] X} {B : Z →L[ℂ] Z} (eval : Z → ℤ → X) (ι₀ : X → Z)
    (heval_sub : ∀ z₁ z₂ k, eval (z₁ - z₂) k = eval z₁ k - eval z₂ k)
    (heval_le : ∀ z k, ‖eval z k‖ ≤ ‖z‖) (hι₀_zero : ∀ w, eval (ι₀ w) 0 = w)
    (hpow : ∀ (n : ℕ) (z : Z) (k : ℤ), eval ((B ^ n) z) k = (T ^ n) (eval z (k + (n : ℤ))))
    (hB : Dynamics.IsTopologicallyMixing ⇑B) :
    Dynamics.IsTopologicallyMixing ⇑T := by
  rw [Dynamics.isTopologicallyMixing_clm_iff] at hB ⊢
  intro U V hU ⟨u₀, hu₀⟩ hV ⟨v₀, hv₀⟩
  obtain ⟨ε₁, ε₂, hε₁, hε₂, hballU, hballV⟩ := open_ball_pair_min hU hu₀ hV hv₀
  let ε : ℝ := min ε₁ ε₂
  have hε : 0 < ε := lt_min hε₁ hε₂
  obtain ⟨N₁, hN₁⟩ := hB (Metric.ball (ι₀ u₀) (ε / 2)) (Metric.ball 0 (ε / 2))
    Metric.isOpen_ball (Metric.nonempty_ball.mpr (half_pos hε))
    Metric.isOpen_ball (Metric.nonempty_ball.mpr (half_pos hε))
  obtain ⟨N₂, hN₂⟩ := hB (Metric.ball 0 (ε / 2)) (Metric.ball (ι₀ v₀) (ε / 2))
    Metric.isOpen_ball (Metric.nonempty_ball.mpr (half_pos hε))
    Metric.isOpen_ball (Metric.nonempty_ball.mpr (half_pos hε))
  refine ⟨max N₁ N₂, fun n hn ↦ ?_⟩
  obtain ⟨_, ⟨z₁, hz₁, rfl⟩, hBz₁⟩ := hN₁ n ((le_max_left _ _).trans hn)
  obtain ⟨_, ⟨z₂, hz₂, rfl⟩, hBz₂⟩ := hN₂ n ((le_max_right _ _).trans hn)
  let w : X := eval z₁ 0 + eval z₂ (n : ℤ)
  have hz₁_u₀ : ‖eval z₁ 0 - u₀‖ < ε / 2 := by
    rw [← hι₀_zero u₀, ← heval_sub]
    exact (heval_le _ 0).trans_lt (by simpa [dist_eq_norm] using hz₁)
  have hTz₁ : ‖(T ^ n) (eval z₁ 0)‖ < ε / 2 := by
    have h1 := hpow n z₁ (-(n : ℤ)); rw [neg_add_cancel] at h1; rw [← h1]
    exact (heval_le _ (-(n : ℤ))).trans_lt (by simpa [dist_eq_norm] using hBz₁)
  have hz₂_n : ‖eval z₂ (n : ℤ)‖ < ε / 2 :=
    (heval_le z₂ (n : ℤ)).trans_lt (by simpa [dist_eq_norm] using hz₂)
  have hTz₂ : ‖(T ^ n) (eval z₂ (n : ℤ)) - v₀‖ < ε / 2 := by
    have h1 := hpow n z₂ 0; rw [zero_add] at h1; rw [← h1, ← hι₀_zero v₀, ← heval_sub]
    exact (heval_le _ 0).trans_lt (by simpa [dist_eq_norm] using hBz₂)
  refine ⟨(T ^ n) w, ⟨w, hballU (Metric.mem_ball.mpr ?_), rfl⟩, hballV (Metric.mem_ball.mpr ?_)⟩
  · rw [dist_eq_norm, show w - u₀ = (eval z₁ 0 - u₀) + eval z₂ (n : ℤ) by dsimp only [w]; abel]
    exact (norm_add_le _ _).trans_lt ((add_lt_add hz₁_u₀ hz₂_n).trans_le (by
      rw [add_halves]; exact min_le_left ε₁ ε₂))
  · rw [dist_eq_norm, show (T ^ n) w - v₀ =
        (T ^ n) (eval z₁ 0) + ((T ^ n) (eval z₂ (n : ℤ)) - v₀) by
      dsimp only [w]; rw [map_add]; abel]
    exact (norm_add_le _ _).trans_lt ((add_lt_add hTz₁ hTz₂).trans_le (by
      rw [add_halves]; exact min_le_right ε₁ ε₂))

/-- If `T` is topologically mixing, then `generalizedShiftLp p T` (`1 ≤ p < ∞`) is topologically
mixing. -/
theorem isTopologicallyMixing_generalizedShiftLp (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ⊤)
    {T : X →L[ℂ] X} (hT : Dynamics.IsTopologicallyMixing ⇑T) :
    Dynamics.IsTopologicallyMixing ⇑(generalizedShiftLp p T) :=
  isTopologicallyMixing_of_shift_decomp (fun z k ↦ z k)
    (fun k ↦ lp.singleContinuousLinearMap ℂ (fun _ : ℤ ↦ X) p k)
    (fun z ↦ (lp.hasSum_single hp z).congr_fun fun k ↦
      lp.singleContinuousLinearMap_apply (𝕜 := ℂ) (E := fun _ : ℤ ↦ X) (p := p) k (z k))
    (fun k w ↦ by
      rw [lp.singleContinuousLinearMap_apply]
      exact (lp.norm_single (E := fun _ : ℤ ↦ X) (zero_lt_one.trans_le Fact.out) k w).le)
    (fun n m w ↦ by
      simp only [lp.singleContinuousLinearMap_apply]
      exact generalizedShiftLp_pow_single p T n m w) hT

/-- `generalizedShiftLp p T` (`1 ≤ p < ∞`) is topologically mixing iff `T` is topologically
mixing (`[mp]`, Corollary 3.2). -/
theorem isTopologicallyMixing_generalizedShiftLp_iff (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ⊤)
    (T : X →L[ℂ] X) :
    Dynamics.IsTopologicallyMixing ⇑(generalizedShiftLp p T) ↔
      Dynamics.IsTopologicallyMixing ⇑T :=
  ⟨isTopologicallyMixing_base_of_shift (fun z k ↦ z k)
    (lp.single (E := fun _ : ℤ ↦ X) p (0 : ℤ)) (fun _ _ _ ↦ rfl)
    (fun z k ↦ lp.norm_apply_le_norm (zero_lt_one.trans_le Fact.out).ne' z k)
    (fun w ↦ lp.single_apply_self (E := fun _ : ℤ ↦ X) p (0 : ℤ) w)
    (generalizedShiftLp_pow_apply p T),
    isTopologicallyMixing_generalizedShiftLp p hp⟩

/-- If `T` is topologically mixing, then `generalizedShiftC0 T` is topologically mixing. -/
theorem isTopologicallyMixing_generalizedShiftC0 {T : X →L[ℂ] X}
    (hT : Dynamics.IsTopologicallyMixing ⇑T) :
    Dynamics.IsTopologicallyMixing ⇑(generalizedShiftC0 T) :=
  isTopologicallyMixing_of_shift_decomp (fun z k ↦ z k)
    (fun k ↦ C0DirectSum.single (𝕜 := ℂ) (X := fun _ : ℤ ↦ X) k)
    (fun z ↦ C0DirectSum.hasSum_single z)
    (fun k w ↦ (C0DirectSum.norm_single (𝕜 := ℂ) (X := fun _ : ℤ ↦ X) k w).le)
    (fun n m w ↦ generalizedShiftC0_pow_single T n m w) hT

/-- `generalizedShiftC0 T` is topologically mixing iff `T` is topologically mixing (`[mp]`,
Corollary 3.2). -/
theorem isTopologicallyMixing_generalizedShiftC0_iff (T : X →L[ℂ] X) :
    Dynamics.IsTopologicallyMixing ⇑(generalizedShiftC0 T) ↔
      Dynamics.IsTopologicallyMixing ⇑T :=
  ⟨isTopologicallyMixing_base_of_shift (fun z k ↦ z k)
    (C0DirectSum.single (𝕜 := ℂ) (X := fun _ : ℤ ↦ X) (0 : ℤ)) (fun _ _ _ ↦ rfl)
    (fun z k ↦ C0DirectSum.norm_apply_le_norm z k)
    (fun w ↦ C0DirectSum.single_eq_same (𝕜 := ℂ) (X := fun _ : ℤ ↦ X) (0 : ℤ) w)
    (generalizedShiftC0_pow_apply T),
    isTopologicallyMixing_generalizedShiftC0⟩

end GeneralizedShiftMixing

/-! ### 2b. Weak mixing and hypercyclicity of generalized shifts (`[mp]`, Corollary 2.8) -/

section GeneralizedShiftWeakMixing
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]

private lemma prodMap_pow_apply_gs {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℂ Z]
    (B : Z →L[ℂ] Z) (n : ℕ) (p : Z × Z) :
    ((B.prodMap B) ^ n) p = ((B ^ n) p.1, (B ^ n) p.2) := by
  induction n generalizing p with
  | zero => simp
  | succ n ih =>
    rw [Dynamics.clm_pow_apply_eq_iterate, Function.iterate_succ_apply,
      ← Dynamics.clm_pow_apply_eq_iterate, ih]
    simp [Dynamics.clm_pow_apply_eq_iterate, Function.iterate_succ_apply]

private lemma isTopologicallyTransitive_prodMap_iff_weaklyMixing {Z : Type*}
    [NormedAddCommGroup Z] [NormedSpace ℂ Z] (B : Z →L[ℂ] Z) :
    Dynamics.IsTopologicallyTransitive (⇑(B.prodMap B)) ↔
      Dynamics.IsTopologicallyWeaklyMixing ⇑B := by
  rw [ContinuousLinearMap.coe_prodMap', ← Dynamics.isTopologicallyWeaklyMixing_iff]

private theorem isTopologicallyWeaklyMixing_of_shift_decomp {Z : Type*}
    [NormedAddCommGroup Z] [NormedSpace ℂ Z]
    {T : X →L[ℂ] X} {B : Z →L[ℂ] Z} (eval : Z → ℤ → X) (ι : ℤ → X →L[ℂ] Z)
    (hsum : ∀ z : Z, HasSum (fun k : ℤ ↦ ι k (eval z k)) z)
    (hnorm : ∀ (k : ℤ) (w : X), ‖ι k w‖ ≤ ‖w‖)
    (hpow : ∀ (n : ℕ) (m : ℤ) (w : X), (B ^ n) (ι m w) = ι (m - (n : ℤ)) ((T ^ n) w))
    (hT : Dynamics.IsTopologicallyWeaklyMixing ⇑T) :
    Dynamics.IsTopologicallyWeaklyMixing ⇑B := by
  rw [← isTopologicallyTransitive_prodMap_iff_weaklyMixing]
  rw [Dynamics.isTopologicallyTransitive_clm_iff]
  intro U V hU ⟨u₀, hu₀⟩ hV ⟨v₀, hv₀⟩
  obtain ⟨ε₁, ε₂, hε₁, hε₂, hballU, hballV⟩ := open_ball_pair_min hU hu₀ hV hv₀
  let ε : ℝ := min ε₁ ε₂
  have hε : 0 < ε := lt_min hε₁ hε₂
  obtain ⟨S₁₁, hS₁₁⟩ := Metric.tendsto_atTop.mp (hsum u₀.1) (ε / 2) (half_pos hε)
  obtain ⟨S₁₂, hS₁₂⟩ := Metric.tendsto_atTop.mp (hsum u₀.2) (ε / 2) (half_pos hε)
  obtain ⟨S₂₁, hS₂₁⟩ := Metric.tendsto_atTop.mp (hsum v₀.1) (ε / 2) (half_pos hε)
  obtain ⟨S₂₂, hS₂₂⟩ := Metric.tendsto_atTop.mp (hsum v₀.2) (ε / 2) (half_pos hε)
  let M : ℕ := ((S₁₁ ∪ S₁₂) ∪ (S₂₁ ∪ S₂₂)).sup Int.natAbs
  let I : Finset ℤ := Finset.Icc (-(M : ℤ)) (M : ℤ)
  have hI_ne : I.Nonempty := ⟨0, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩
  let u₁ : Z × Z := (∑ k ∈ I, ι k (eval u₀.1 k), ∑ k ∈ I, ι k (eval u₀.2 k))
  let v₁ : Z × Z := (∑ k ∈ I, ι k (eval v₀.1 k), ∑ k ∈ I, ι k (eval v₀.2 k))
  have hu₁_1 : dist u₁.1 u₀.1 < ε / 2 := hS₁₁ I fun k hk ↦
    mem_Icc_of_subset_sup_natAbs le_rfl (Finset.mem_union_left _ (Finset.mem_union_left _ hk))
  have hu₁_2 : dist u₁.2 u₀.2 < ε / 2 := hS₁₂ I fun k hk ↦
    mem_Icc_of_subset_sup_natAbs le_rfl (Finset.mem_union_left _ (Finset.mem_union_right _ hk))
  have hv₁_1 : dist v₁.1 v₀.1 < ε / 2 := hS₂₁ I fun k hk ↦
    mem_Icc_of_subset_sup_natAbs le_rfl (Finset.mem_union_right _ (Finset.mem_union_left _ hk))
  have hv₁_2 : dist v₁.2 v₀.2 < ε / 2 := hS₂₂ I fun k hk ↦
    mem_Icc_of_subset_sup_natAbs le_rfl (Finset.mem_union_right _ (Finset.mem_union_right _ hk))
  have hu₁ : dist u₁ u₀ < ε / 2 := (Prod.dist_eq (x := u₁) (y := u₀)).symm ▸ max_lt hu₁_1 hu₁_2
  have hv₁ : dist v₁ v₀ < ε / 2 := (Prod.dist_eq (x := v₁) (y := v₀)).symm ▸ max_lt hv₁_1 hv₁_2
  have hcard_pos : (0 : ℝ) < (I.card : ℝ) := Nat.cast_pos.mpr hI_ne.card_pos
  let δ : ℝ := (ε / 2) / (2 * (I.card : ℝ))
  have hδ : 0 < δ := div_pos (half_pos hε) (mul_pos two_pos hcard_pos)
  let N_sh : ℕ := 2 * M + 1
  have hT_wm : Dynamics.IsTopologicallyWeaklyMixing ⇑T := hT
  have hStep : ∀ (m : ℕ) (U_s V_s : Fin (m + 1) → Set X),
      (∀ i, IsOpen (U_s i) ∧ (U_s i).Nonempty) →
      (∀ i, IsOpen (V_s i) ∧ (V_s i).Nonempty) →
      ∃ n ≥ N_sh, ∀ i : Fin (m + 1), ∃ x ∈ U_s i, (T ^ n) x ∈ V_s i := by
    intro m
    induction m with
    | zero =>
      intro U_s V_s hU_s hV_s
      obtain ⟨a, ha⟩ := hT_wm.hasLongReturnIntervals_clm (U_s 0) (V_s 0)
        (hU_s 0).1 (hU_s 0).2 (hV_s 0).1 (hV_s 0).2 N_sh
      obtain ⟨_, ⟨x, hx, rfl⟩, hy⟩ := ha N_sh le_rfl
      refine ⟨a + N_sh, Nat.le_add_left _ _, fun i ↦ ?_⟩
      rw [Fin.eq_zero i]
      exact ⟨x, hx, by rwa [Dynamics.clm_pow_apply_eq_iterate]⟩
    | succ m ih =>
      intro U_s V_s hU_s hV_s
      let j1 : Fin (m + 2) := (0 : Fin (m + 1)).succ
      obtain ⟨r, ⟨x₁, y₁⟩, ⟨⟨x0, y0⟩, ⟨hx0, hy0⟩, hmap⟩, hx₁, hy₁⟩ :=
        (Dynamics.isTopologicallyTransitive_iff.mp
          (Dynamics.isTopologicallyWeaklyMixing_iff.mp hT_wm))
          (U_s 0 ×ˢ V_s 0) (U_s j1 ×ˢ V_s j1)
          ((hU_s 0).1.prod (hV_s 0).1) ((hU_s 0).2.prod (hV_s 0).2)
          ((hU_s j1).1.prod (hV_s j1).1) ((hU_s j1).2.prod (hV_s j1).2)
      have hmap_iterate : (Prod.map (⇑T) (⇑T))^[r] (x0, y0) = ((⇑T)^[r] x0, (⇑T)^[r] y0) := by
        clear hx0 hy0 hx₁ hy₁ hmap
        induction r generalizing x0 y0 with
        | zero => rfl
        | succ k ihk =>
          rw [Function.iterate_succ_apply, Prod.map_apply, ihk]
          rfl
      rw [hmap_iterate, Prod.mk.injEq] at hmap
      let U' := U_s 0 ∩ (⇑T)^[r] ⁻¹' U_s j1
      let V' := V_s 0 ∩ (⇑T)^[r] ⁻¹' V_s j1
      have hU' : IsOpen U' ∧ U'.Nonempty :=
        ⟨(hU_s 0).1.inter ((hU_s j1).1.preimage (T.continuous.iterate r)),
          ⟨x0, hx0, by simpa [hmap.1]⟩⟩
      have hV' : IsOpen V' ∧ V'.Nonempty :=
        ⟨(hV_s 0).1.inter ((hV_s j1).1.preimage (T.continuous.iterate r)),
          ⟨y0, hy0, by simpa [hmap.2]⟩⟩
      obtain ⟨n, hn_ge, hn⟩ := ih
        (Fin.cases U' fun j ↦ U_s j.succ.succ) (Fin.cases V' fun j ↦ V_s j.succ.succ)
        (Fin.cases hU' fun j ↦ hU_s j.succ.succ) (Fin.cases hV' fun j ↦ hV_s j.succ.succ)
      refine ⟨n, hn_ge, fun i ↦ Fin.cases ?_ (fun a ↦ Fin.cases ?_ (fun j ↦ hn j.succ) a) i⟩
      · obtain ⟨x, hx, hTx⟩ := hn 0
        exact ⟨x, hx.1, hTx.1⟩
      · obtain ⟨x, hx, hTx⟩ := hn 0
        refine ⟨(⇑T)^[r] x, hx.2, ?_⟩
        rw [Dynamics.clm_pow_apply_eq_iterate] at hTx ⊢
        rw [← Function.iterate_add_apply, Nat.add_comm n r, Function.iterate_add_apply]
        exact hTx.2
  let eFin : Fin I.card ≃ I := (Finset.equivFinOfCardEq (rfl : I.card = I.card)).symm
  let mTot : ℕ := 4 * I.card
  have hm_pos : 0 < mTot := Nat.mul_pos (by omega) hI_ne.card_pos
  obtain ⟨mPred, hmPred⟩ := Nat.exists_eq_succ_of_ne_zero hm_pos.ne'
  let eIdx : Fin (mPred + 1) ≃ Fin 4 × I :=
    (finCongr hmPred.symm).trans
      (finProdFinEquiv.symm.trans (Equiv.prodCongr (Equiv.refl (Fin 4)) eFin))
  let centerU : Fin 4 × I → X := fun
    | (0, k) => eval u₀.1 k.1
    | (1, k) => eval u₀.2 k.1
    | (2, _) => 0
    | (3, _) => 0
  let centerV : Fin 4 × I → X := fun
    | (0, _) => 0
    | (1, _) => 0
    | (2, k) => eval v₀.1 k.1
    | (3, k) => eval v₀.2 k.1
  let U_s : Fin (mPred + 1) → Set X := fun i ↦ Metric.ball (centerU (eIdx i)) δ
  let V_s : Fin (mPred + 1) → Set X := fun i ↦ Metric.ball (centerV (eIdx i)) δ
  obtain ⟨n, _, hn⟩ := hStep mPred U_s V_s
    (fun i ↦ ⟨Metric.isOpen_ball, Metric.nonempty_ball.mpr hδ⟩)
    (fun i ↦ ⟨Metric.isOpen_ball, Metric.nonempty_ball.mpr hδ⟩)
  have h1 : ∀ k : I, ∃ x : X, ‖x - eval u₀.1 k.1‖ < δ ∧ ‖(T ^ n) x‖ < δ := fun k ↦ by
    obtain ⟨x, hxU, hxV⟩ := hn (eIdx.symm (0, k))
    simp only [U_s, V_s, Equiv.apply_symm_apply, centerU, centerV, Metric.mem_ball,
      dist_eq_norm, sub_zero] at hxU hxV
    exact ⟨x, hxU, hxV⟩
  have h2 : ∀ k : I, ∃ x : X, ‖x - eval u₀.2 k.1‖ < δ ∧ ‖(T ^ n) x‖ < δ := fun k ↦ by
    obtain ⟨x, hxU, hxV⟩ := hn (eIdx.symm (1, k))
    simp only [U_s, V_s, Equiv.apply_symm_apply, centerU, centerV, Metric.mem_ball,
      dist_eq_norm, sub_zero] at hxU hxV
    exact ⟨x, hxU, hxV⟩
  have h3 : ∀ k : I, ∃ y : X, ‖y‖ < δ ∧ ‖(T ^ n) y - eval v₀.1 k.1‖ < δ := fun k ↦ by
    obtain ⟨y, hyU, hyV⟩ := hn (eIdx.symm (2, k))
    simp only [U_s, V_s, Equiv.apply_symm_apply, centerU, centerV, Metric.mem_ball,
      dist_eq_norm, sub_zero] at hyU hyV
    exact ⟨y, hyU, hyV⟩
  have h4 : ∀ k : I, ∃ y : X, ‖y‖ < δ ∧ ‖(T ^ n) y - eval v₀.2 k.1‖ < δ := fun k ↦ by
    obtain ⟨y, hyU, hyV⟩ := hn (eIdx.symm (3, k))
    simp only [U_s, V_s, Equiv.apply_symm_apply, centerU, centerV, Metric.mem_ball,
      dist_eq_norm, sub_zero] at hyU hyV
    exact ⟨y, hyU, hyV⟩
  choose xFun1 hxFun1 using h1
  choose xFun2 hxFun2 using h2
  choose yFun1 hyFun1 using h3
  choose yFun2 hyFun2 using h4
  let z : Z × Z :=
    ((∑ k ∈ I.attach, ι k.1 (xFun1 k)) + (∑ k ∈ I.attach, ι (k.1 + (n : ℤ)) (yFun1 k)),
     (∑ k ∈ I.attach, ι k.1 (xFun2 k)) + (∑ k ∈ I.attach, ι (k.1 + (n : ℤ)) (yFun2 k)))
  have hIatt_ne : I.attach.Nonempty := Finset.attach_nonempty_iff.mpr hI_ne
  have hsum_δ : (∑ _k ∈ I.attach, δ) + (∑ _k ∈ I.attach, δ) = ε / 2 := by
    simp only [Finset.sum_const, nsmul_eq_mul, Finset.card_attach, δ]
    have hne : (I.card : ℝ) ≠ 0 := hcard_pos.ne'
    field_simp [hne]; ring
  have hz_1 : dist z.1 u₁.1 < ε / 2 := by
    rw [dist_eq_norm, show u₁.1 = ∑ k ∈ I.attach, ι k.1 (eval u₀.1 k.1) from
        (Finset.sum_attach I _).symm,
      show z.1 - ∑ k ∈ I.attach, ι k.1 (eval u₀.1 k.1) =
        (∑ k ∈ I.attach, ι k.1 (xFun1 k - eval u₀.1 k.1)) +
          (∑ k ∈ I.attach, ι (k.1 + (n : ℤ)) (yFun1 k)) by
        simp only [z, add_sub_right_comm, ← Finset.sum_sub_distrib, map_sub]]
    exact ((norm_add_le _ _).trans (add_le_add (norm_sum_le _ _) (norm_sum_le _ _))).trans_lt <|
      ((add_le_add (Finset.sum_le_sum fun _ _ ↦ hnorm _ _)
          (Finset.sum_le_sum fun _ _ ↦ hnorm _ _)).trans_lt
        (add_lt_add (Finset.sum_lt_sum_of_nonempty hIatt_ne fun k _ ↦ (hxFun1 k).1)
          (Finset.sum_lt_sum_of_nonempty hIatt_ne fun k _ ↦ (hyFun1 k).1))).trans_eq hsum_δ
  have hz_2 : dist z.2 u₁.2 < ε / 2 := by
    rw [dist_eq_norm, show u₁.2 = ∑ k ∈ I.attach, ι k.1 (eval u₀.2 k.1) from
        (Finset.sum_attach I _).symm,
      show z.2 - ∑ k ∈ I.attach, ι k.1 (eval u₀.2 k.1) =
        (∑ k ∈ I.attach, ι k.1 (xFun2 k - eval u₀.2 k.1)) +
          (∑ k ∈ I.attach, ι (k.1 + (n : ℤ)) (yFun2 k)) by
        simp only [z, add_sub_right_comm, ← Finset.sum_sub_distrib, map_sub]]
    exact ((norm_add_le _ _).trans (add_le_add (norm_sum_le _ _) (norm_sum_le _ _))).trans_lt <|
      ((add_le_add (Finset.sum_le_sum fun _ _ ↦ hnorm _ _)
          (Finset.sum_le_sum fun _ _ ↦ hnorm _ _)).trans_lt
        (add_lt_add (Finset.sum_lt_sum_of_nonempty hIatt_ne fun k _ ↦ (hxFun2 k).1)
          (Finset.sum_lt_sum_of_nonempty hIatt_ne fun k _ ↦ (hyFun2 k).1))).trans_eq hsum_δ
  have hBz1 : dist ((B ^ n) z.1) v₁.1 < ε / 2 := by
    have hBz : (B ^ n) z.1 = (∑ k ∈ I.attach, ι (k.1 - (n : ℤ)) ((T ^ n) (xFun1 k))) +
        (∑ k ∈ I.attach, ι k.1 ((T ^ n) (yFun1 k))) := by
      simp only [z, map_add, map_sum, hpow, add_sub_cancel_right]
    rw [dist_eq_norm, hBz, show v₁.1 = ∑ k ∈ I.attach, ι k.1 (eval v₀.1 k.1) from
        (Finset.sum_attach I _).symm,
      show (∑ k ∈ I.attach, ι (k.1 - (n : ℤ)) ((T ^ n) (xFun1 k))) +
          (∑ k ∈ I.attach, ι k.1 ((T ^ n) (yFun1 k))) -
          (∑ k ∈ I.attach, ι k.1 (eval v₀.1 k.1)) =
        (∑ k ∈ I.attach, ι (k.1 - (n : ℤ)) ((T ^ n) (xFun1 k))) +
          (∑ k ∈ I.attach, ι k.1 ((T ^ n) (yFun1 k) - eval v₀.1 k.1)) by
        rw [add_sub_assoc, ← Finset.sum_sub_distrib]; simp only [map_sub]]
    exact ((norm_add_le _ _).trans (add_le_add (norm_sum_le _ _) (norm_sum_le _ _))).trans_lt <|
      ((add_le_add (Finset.sum_le_sum fun _ _ ↦ hnorm _ _)
          (Finset.sum_le_sum fun _ _ ↦ hnorm _ _)).trans_lt
        (add_lt_add (Finset.sum_lt_sum_of_nonempty hIatt_ne fun k _ ↦ (hxFun1 k).2)
          (Finset.sum_lt_sum_of_nonempty hIatt_ne fun k _ ↦ (hyFun1 k).2))).trans_eq hsum_δ
  have hBz2 : dist ((B ^ n) z.2) v₁.2 < ε / 2 := by
    have hBz : (B ^ n) z.2 = (∑ k ∈ I.attach, ι (k.1 - (n : ℤ)) ((T ^ n) (xFun2 k))) +
        (∑ k ∈ I.attach, ι k.1 ((T ^ n) (yFun2 k))) := by
      simp only [z, map_add, map_sum, hpow, add_sub_cancel_right]
    rw [dist_eq_norm, hBz, show v₁.2 = ∑ k ∈ I.attach, ι k.1 (eval v₀.2 k.1) from
        (Finset.sum_attach I _).symm,
      show (∑ k ∈ I.attach, ι (k.1 - (n : ℤ)) ((T ^ n) (xFun2 k))) +
          (∑ k ∈ I.attach, ι k.1 ((T ^ n) (yFun2 k))) -
          (∑ k ∈ I.attach, ι k.1 (eval v₀.2 k.1)) =
        (∑ k ∈ I.attach, ι (k.1 - (n : ℤ)) ((T ^ n) (xFun2 k))) +
          (∑ k ∈ I.attach, ι k.1 ((T ^ n) (yFun2 k) - eval v₀.2 k.1)) by
        rw [add_sub_assoc, ← Finset.sum_sub_distrib]; simp only [map_sub]]
    exact ((norm_add_le _ _).trans (add_le_add (norm_sum_le _ _) (norm_sum_le _ _))).trans_lt <|
      ((add_le_add (Finset.sum_le_sum fun _ _ ↦ hnorm _ _)
          (Finset.sum_le_sum fun _ _ ↦ hnorm _ _)).trans_lt
        (add_lt_add (Finset.sum_lt_sum_of_nonempty hIatt_ne fun k _ ↦ (hxFun2 k).2)
          (Finset.sum_lt_sum_of_nonempty hIatt_ne fun k _ ↦ (hyFun2 k).2))).trans_eq hsum_δ
  have hz_u : dist z u₀ < ε :=
    (dist_triangle z u₁ u₀).trans_lt <|
      (add_lt_add ((Prod.dist_eq (x := z) (y := u₁)).symm ▸ max_lt hz_1 hz_2) hu₁).trans_eq
        (add_halves ε)
  have hBz_v : dist (((B.prodMap B) ^ n) z) v₀ < ε := by
    rw [prodMap_pow_apply_gs]
    have hBz : dist ((B ^ n) z.1, (B ^ n) z.2) v₁ < ε / 2 :=
      (Prod.dist_eq (x := ((B ^ n) z.1, (B ^ n) z.2)) (y := v₁)).symm ▸ max_lt hBz1 hBz2
    exact (dist_triangle _ v₁ v₀).trans_lt ((add_lt_add hBz hv₁).trans_eq (add_halves ε))
  exact ⟨n, ((B.prodMap B) ^ n) z, ⟨z, hballU (Metric.mem_ball.mpr (hz_u.trans_le
    (min_le_left _ _))), rfl⟩, hballV (Metric.mem_ball.mpr (hBz_v.trans_le (min_le_right _ _)))⟩

private lemma exists_large_iterate_mem_of_isTopologicallyTransitive {Z : Type*}
    [NormedAddCommGroup Z] [NormedSpace ℂ Z] [Nontrivial Z]
    {B : Z →L[ℂ] Z} (hB : Dynamics.IsTopologicallyTransitive ⇑B)
    {A C : Set Z} (hA : IsOpen A) (hAne : A.Nonempty) (hC : IsOpen C) (hCne : C.Nonempty)
    (M : ℕ) : ∃ n > M, ∃ z ∈ A, (B ^ n) z ∈ C := by
  classical
  have hZ_perf : PerfectSpace Z := perfectSpace_of_module ℂ Z
  obtain ⟨a₀, ha₀⟩ := hAne
  obtain ⟨c₀, hc₀⟩ := hCne
  let s : Finset Z := (Finset.range (M + 1)).image fun j : ℕ ↦ (B ^ j) a₀
  have hC_s : (C \ (s : Set Z)).Nonempty := by
    have hrec : ∀ t : Finset Z, (C \ (t : Set Z)).Nonempty := by
      intro t
      induction t using Finset.cons_induction with
      | empty => simpa using ⟨c₀, hc₀⟩
      | cons b t _ ih =>
        obtain ⟨w, hwC, hwt⟩ := ih
        by_cases hwb : w = b
        · subst hwb
          obtain ⟨y, ⟨⟨hyC, hyt⟩, _⟩, hyw⟩ := preperfect_iff_nhds.mp hC.preperfect w hwC _
            ((hC.sdiff t.finite_toSet.isClosed).mem_nhds ⟨hwC, hwt⟩)
          exact ⟨y, hyC, by simp [hyt, hyw]⟩
        · exact ⟨w, hwC, by simp [hwt, hwb]⟩
    exact hrec s
  obtain ⟨c₁, hc₁C, hc₁_notMem⟩ := hC_s
  have hpos_j : ∀ j ∈ Finset.range (M + 1), 0 < dist ((B ^ j) a₀) c₁ := fun j hj ↦
    dist_pos.mpr fun heq ↦ hc₁_notMem (Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨j, hj, heq⟩))
  have hball_ex : ∀ j ∈ Finset.range (M + 1),
      ∃ δ : ℝ, 0 < δ ∧ Disjoint (Metric.ball ((B ^ j) a₀) δ) (Metric.ball c₁ δ) := fun j hj ↦
    ⟨dist ((B ^ j) a₀) c₁ / 2, half_pos (hpos_j j hj),
      Metric.ball_disjoint_ball (by linarith [hpos_j j hj])⟩
  choose δ hδ_pos hδ_disj using fun j : Finset.range (M + 1) ↦ hball_ex j.1 j.2
  let d : ℝ := (Finset.range (M + 1)).attach.inf' (Finset.attach_nonempty_iff.mpr
    ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ M)⟩) δ
  have hd_pos : 0 < d := (Finset.lt_inf'_iff _).mpr fun j _ ↦ hδ_pos j
  let C' : Set Z := C ∩ Metric.ball c₁ d
  have hC'_open : IsOpen C' := hC.inter Metric.isOpen_ball
  have hC'_ne : C'.Nonempty := ⟨c₁, hc₁C, Metric.mem_ball_self hd_pos⟩
  let A' : Set Z := A ∩ ⋂ j ∈ Finset.range (M + 1),
    (B ^ j) ⁻¹' Metric.ball ((B ^ j) a₀) d
  have hA'_open : IsOpen A' := hA.inter <| isOpen_biInter_finset fun j _ ↦
    Metric.isOpen_ball.preimage (B ^ j).continuous
  have hA'_ne : A'.Nonempty := ⟨a₀, ha₀, Set.mem_iInter₂.mpr fun j _ ↦
    Metric.mem_ball_self hd_pos⟩
  obtain ⟨n, _, ⟨z, hzA', rfl⟩, hzC'⟩ :=
    (Dynamics.isTopologicallyTransitive_clm_iff B).mp hB A' C' hA'_open hA'_ne hC'_open hC'_ne
  have hgt : M < n := by
    by_contra hle
    have hn_mem : n ∈ Finset.range (M + 1) := Finset.mem_range.mpr (by omega)
    have hle_d : d ≤ δ ⟨n, hn_mem⟩ := Finset.inf'_le _ (Finset.mem_attach _ _)
    have hz1 := Metric.ball_subset_ball hle_d (Set.mem_iInter₂.mp hzA'.2 n hn_mem)
    have hz2 := Metric.ball_subset_ball hle_d hzC'.2
    exact Set.disjoint_left.mp (hδ_disj ⟨n, hn_mem⟩) hz1 hz2
  exact ⟨n, hgt, z, hzA'.1, hzC'.1⟩

private theorem isTopologicallyWeaklyMixing_base_of_shift_transitive {Z : Type*}
    [NormedAddCommGroup Z] [NormedSpace ℂ Z]
    {T : X →L[ℂ] X} {B : Z →L[ℂ] Z} (eval : Z → ℤ → X) (ι₀ : ℤ → X → Z)
    (heval_add : ∀ z₁ z₂ k, eval (z₁ + z₂) k = eval z₁ k + eval z₂ k)
    (heval_sub : ∀ z₁ z₂ k, eval (z₁ - z₂) k = eval z₁ k - eval z₂ k)
    (heval_le : ∀ z k, ‖eval z k‖ ≤ ‖z‖)
    (hι₀_same : ∀ k w, eval (ι₀ k w) k = w)
    (hι₀_ne : ∀ {k m : ℤ} (w : X), m ≠ k → eval (ι₀ k w) m = 0)
    (hpow : ∀ (n : ℕ) (z : Z) (k : ℤ), eval ((B ^ n) z) k = (T ^ n) (eval z (k + (n : ℤ))))
    (hB : Dynamics.IsTopologicallyTransitive ⇑B) :
    Dynamics.IsTopologicallyWeaklyMixing ⇑T := by
  by_cases hX : Subsingleton X
  · rw [← isTopologicallyTransitive_prodMap_iff_weaklyMixing,
      Dynamics.isTopologicallyTransitive_iff]
    intro U V _ ⟨u, hu⟩ _ ⟨v, hv⟩
    exact ⟨0, u, by simp [hu], Subsingleton.elim v u ▸ hv⟩
  have hX_nt : Nontrivial X := not_subsingleton_iff_nontrivial.mp hX
  have hZ_nt : Nontrivial Z := by
    obtain ⟨x_nt, y_nt, hxy_nt⟩ := hX_nt
    exact ⟨⟨ι₀ 0 x_nt, ι₀ 0 y_nt, fun h ↦ hxy_nt <| by
      have := congrArg (fun z ↦ eval z 0) h
      rwa [hι₀_same, hι₀_same] at this⟩⟩
  rw [← isTopologicallyTransitive_prodMap_iff_weaklyMixing,
    Dynamics.isTopologicallyTransitive_clm_iff]
  intro U V hU ⟨u₀, hu₀⟩ hV ⟨v₀, hv₀⟩
  obtain ⟨U₁, U₂, hU₁, hU₂, hu₁, hu₂, hsubU⟩ := isOpen_prod_iff.mp hU u₀.1 u₀.2 hu₀
  obtain ⟨V₁, V₂, hV₁, hV₂, hv₁, hv₂, hsubV⟩ := isOpen_prod_iff.mp hV v₀.1 v₀.2 hv₀
  obtain ⟨ε₁, hε₁, hballU₁⟩ := Metric.isOpen_iff.mp hU₁ u₀.1 hu₁
  obtain ⟨ε₂, hε₂, hballU₂⟩ := Metric.isOpen_iff.mp hU₂ u₀.2 hu₂
  obtain ⟨δ₁, hδ₁, hballV₁⟩ := Metric.isOpen_iff.mp hV₁ v₀.1 hv₁
  obtain ⟨δ₂, hδ₂, hballV₂⟩ := Metric.isOpen_iff.mp hV₂ v₀.2 hv₂
  let ε : ℝ := min (min ε₁ ε₂) (min δ₁ δ₂)
  have hε : 0 < ε := lt_min (lt_min hε₁ hε₂) (lt_min hδ₁ hδ₂)
  let r : ℝ := ε / 4
  have hr : 0 < r := by dsimp only [r]; linarith
  let src : Z := ι₀ 0 u₀.1 + ι₀ 1 u₀.2
  let tgt : Z := ι₀ 0 v₀.1 + ι₀ 1 v₀.2
  obtain ⟨n, hn2, z, hzA, hBzC⟩ :=
    exists_large_iterate_mem_of_isTopologicallyTransitive hB
      Metric.isOpen_ball (Metric.nonempty_ball (x := src).mpr hr)
      Metric.isOpen_ball (Metric.nonempty_ball (x := tgt).mpr hr) 2
  have hz_dist : ∀ k : ℤ, ‖eval z k - eval src k‖ < r := fun k ↦ by
    rw [← heval_sub]
    exact (heval_le _ k).trans_lt (by simpa [Metric.mem_ball, dist_eq_norm] using hzA)
  have hBz_dist : ∀ k : ℤ, ‖eval ((B ^ n) z) k - eval tgt k‖ < r := fun k ↦ by
    rw [← heval_sub]
    exact (heval_le _ k).trans_lt (by simpa [Metric.mem_ball, dist_eq_norm] using hBzC)
  have hsrc0 : eval src 0 = u₀.1 := by
    rw [heval_add, hι₀_same, hι₀_ne u₀.2 (by omega), add_zero]
  have hsrc1 : eval src 1 = u₀.2 := by
    rw [heval_add, hι₀_ne u₀.1 (by omega), hι₀_same, zero_add]
  have hsrc_n : eval src (n : ℤ) = 0 := by
    rw [heval_add, hι₀_ne u₀.1 (by omega), hι₀_ne u₀.2 (by omega), add_zero]
  have hsrc_n1 : eval src ((n : ℤ) + 1) = 0 := by
    rw [heval_add, hι₀_ne u₀.1 (by omega), hι₀_ne u₀.2 (by omega), add_zero]
  have htgt0 : eval tgt 0 = v₀.1 := by
    rw [heval_add, hι₀_same, hι₀_ne v₀.2 (by omega), add_zero]
  have htgt1 : eval tgt 1 = v₀.2 := by
    rw [heval_add, hι₀_ne v₀.1 (by omega), hι₀_same, zero_add]
  have htgt_mn : eval tgt (-(n : ℤ)) = 0 := by
    rw [heval_add, hι₀_ne v₀.1 (by omega), hι₀_ne v₀.2 (by omega), add_zero]
  have htgt_1mn : eval tgt (1 - (n : ℤ)) = 0 := by
    rw [heval_add, hι₀_ne v₀.1 (by omega), hι₀_ne v₀.2 (by omega), add_zero]
  let x₁ : X := eval z 0 + eval z (n : ℤ)
  let x₂ : X := eval z 1 + eval z ((n : ℤ) + 1)
  have hz0_u1 : ‖eval z 0 - u₀.1‖ < r := by simpa only [hsrc0] using hz_dist 0
  have hz1_u2 : ‖eval z 1 - u₀.2‖ < r := by simpa only [hsrc1] using hz_dist 1
  have hzn_0 : ‖eval z (n : ℤ)‖ < r := by simpa only [hsrc_n, sub_zero] using hz_dist (n : ℤ)
  have hzn1_0 : ‖eval z ((n : ℤ) + 1)‖ < r := by
    simpa only [hsrc_n1, sub_zero] using hz_dist ((n : ℤ) + 1)
  have hTz0 : ‖(T ^ n) (eval z 0)‖ < r := by
    have h1 := hpow n z (-(n : ℤ)); rw [neg_add_cancel] at h1
    simpa only [h1, htgt_mn, sub_zero] using hBz_dist (-(n : ℤ))
  have hTz1 : ‖(T ^ n) (eval z 1)‖ < r := by
    have h1 := hpow n z (1 - (n : ℤ)); rw [sub_add_cancel] at h1
    simpa only [h1, htgt_1mn, sub_zero] using hBz_dist (1 - (n : ℤ))
  have hTzn : ‖(T ^ n) (eval z (n : ℤ)) - v₀.1‖ < r := by
    have h1 := hpow n z 0; rw [zero_add] at h1
    simpa only [h1, htgt0] using hBz_dist 0
  have hTzn1 : ‖(T ^ n) (eval z ((n : ℤ) + 1)) - v₀.2‖ < r := by
    have h1 := hpow n z 1
    rw [add_comm 1 (n : ℤ)] at h1
    simpa only [h1, htgt1] using hBz_dist 1
  have hr2_ε₁ : r + r < ε₁ := by
    have h1 : ε ≤ ε₁ := (min_le_left _ _).trans (min_le_left _ _)
    dsimp only [r]; linarith
  have hr2_ε₂ : r + r < ε₂ := by
    have h1 : ε ≤ ε₂ := (min_le_left _ _).trans (min_le_right _ _)
    dsimp only [r]; linarith
  have hr2_δ₁ : r + r < δ₁ := by
    have h1 : ε ≤ δ₁ := (min_le_right _ _).trans (min_le_left _ _)
    dsimp only [r]; linarith
  have hr2_δ₂ : r + r < δ₂ := by
    have h1 : ε ≤ δ₂ := (min_le_right _ _).trans (min_le_right _ _)
    dsimp only [r]; linarith
  have hx1_U1 : x₁ ∈ U₁ := hballU₁ <| Metric.mem_ball.mpr <| by
    rw [dist_eq_norm, show x₁ - u₀.1 = (eval z 0 - u₀.1) + eval z (n : ℤ) by
      dsimp only [x₁]; abel]
    exact (norm_add_le _ _).trans_lt ((add_lt_add hz0_u1 hzn_0).trans hr2_ε₁)
  have hx2_U2 : x₂ ∈ U₂ := hballU₂ <| Metric.mem_ball.mpr <| by
    rw [dist_eq_norm, show x₂ - u₀.2 = (eval z 1 - u₀.2) + eval z ((n : ℤ) + 1) by
      dsimp only [x₂]; abel]
    exact (norm_add_le _ _).trans_lt ((add_lt_add hz1_u2 hzn1_0).trans hr2_ε₂)
  have hTx1_V1 : (T ^ n) x₁ ∈ V₁ := hballV₁ <| Metric.mem_ball.mpr <| by
    rw [dist_eq_norm, show (T ^ n) x₁ - v₀.1 =
        (T ^ n) (eval z 0) + ((T ^ n) (eval z (n : ℤ)) - v₀.1) by
      dsimp only [x₁]; rw [map_add]; abel]
    exact (norm_add_le _ _).trans_lt ((add_lt_add hTz0 hTzn).trans hr2_δ₁)
  have hTx2_V2 : (T ^ n) x₂ ∈ V₂ := hballV₂ <| Metric.mem_ball.mpr <| by
    rw [dist_eq_norm, show (T ^ n) x₂ - v₀.2 =
        (T ^ n) (eval z 1) + ((T ^ n) (eval z ((n : ℤ) + 1)) - v₀.2) by
      dsimp only [x₂]; rw [map_add]; abel]
    exact (norm_add_le _ _).trans_lt ((add_lt_add hTz1 hTzn1).trans hr2_δ₂)
  refine ⟨n, ((T.prodMap T) ^ n) (x₁, x₂), ⟨(x₁, x₂), hsubU ⟨hx1_U1, hx2_U2⟩, rfl⟩, ?_⟩
  rw [prodMap_pow_apply_gs]
  exact hsubV ⟨hTx1_V1, hTx2_V2⟩

private lemma separableSpace_c0DirectSum_of_separable {ι : Type*} [Countable ι]
    [TopologicalSpace.SeparableSpace X] :
    TopologicalSpace.SeparableSpace (C0DirectSum ℂ (fun _ : ι ↦ X)) := by
  classical
  set S : Set (C0DirectSum ℂ (fun _ : ι ↦ X)) :=
    ⋃ i, Set.range (C0DirectSum.single (𝕜 := ℂ) (X := fun _ : ι ↦ X) i)
  have hS : TopologicalSpace.IsSeparable S := .iUnion fun i ↦
    TopologicalSpace.isSeparable_range
      (C0DirectSum.single (𝕜 := ℂ) (X := fun _ : ι ↦ X) i).continuous
  rw [← TopologicalSpace.isSeparable_univ_iff]
  refine (hS.span (R := ℕ)).closure.mono fun z _ ↦
    mem_closure_of_tendsto (C0DirectSum.hasSum_single z)
      (Filter.Eventually.of_forall fun _ ↦
        Submodule.sum_mem _ fun i _ ↦ Submodule.subset_span (Set.mem_iUnion.2 ⟨i, z i, rfl⟩))

/-- If `T` is topologically weakly mixing, then `generalizedShiftLp p T` (`1 ≤ p < ∞`) is
topologically weakly mixing. -/
theorem isTopologicallyWeaklyMixing_generalizedShiftLp (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ⊤)
    {T : X →L[ℂ] X} (hT : Dynamics.IsTopologicallyWeaklyMixing ⇑T) :
    Dynamics.IsTopologicallyWeaklyMixing ⇑(generalizedShiftLp p T) :=
  isTopologicallyWeaklyMixing_of_shift_decomp (fun z k ↦ z k)
    (fun k ↦ lp.singleContinuousLinearMap ℂ (fun _ : ℤ ↦ X) p k)
    (fun z ↦ (lp.hasSum_single hp z).congr_fun fun k ↦
      lp.singleContinuousLinearMap_apply (𝕜 := ℂ) (E := fun _ : ℤ ↦ X) (p := p) k (z k))
    (fun k w ↦ by
      rw [lp.singleContinuousLinearMap_apply]
      exact (lp.norm_single (E := fun _ : ℤ ↦ X) (zero_lt_one.trans_le Fact.out) k w).le)
    (fun n m w ↦ by
      simp only [lp.singleContinuousLinearMap_apply]
      exact generalizedShiftLp_pow_single p T n m w) hT

/-- `generalizedShiftLp p T` (`1 ≤ p < ∞`) is topologically weakly mixing iff `T` is topologically
weakly mixing (`[mp]`, Corollary 2.8). -/
theorem isTopologicallyWeaklyMixing_generalizedShiftLp_iff (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (hp : p ≠ ⊤) (T : X →L[ℂ] X) :
    Dynamics.IsTopologicallyWeaklyMixing ⇑(generalizedShiftLp p T) ↔
      Dynamics.IsTopologicallyWeaklyMixing ⇑T :=
  ⟨fun hB ↦ isTopologicallyWeaklyMixing_base_of_shift_transitive (fun z k ↦ z k)
    (lp.single (E := fun _ : ℤ ↦ X) p) (fun _ _ _ ↦ rfl) (fun _ _ _ ↦ rfl)
    (fun z k ↦ lp.norm_apply_le_norm (zero_lt_one.trans_le Fact.out).ne' z k)
    (fun k w ↦ lp.single_apply_self (E := fun _ : ℤ ↦ X) p k w)
    (fun {_k _m} w hmk ↦ lp.single_apply_ne (E := fun _ : ℤ ↦ X) p _ w hmk)
    (generalizedShiftLp_pow_apply p T) hB.isTopologicallyTransitive,
    isTopologicallyWeaklyMixing_generalizedShiftLp p hp⟩

/-- For a separable Banach space `X` and `1 ≤ p < ∞`, `generalizedShiftLp p T` is hypercyclic iff
it is topologically weakly mixing (`[mp]`, Corollary 2.8). -/
theorem isHypercyclic_generalizedShiftLp_iff_isTopologicallyWeaklyMixing
    [CompleteSpace X] [TopologicalSpace.SeparableSpace X]
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ⊤) (T : X →L[ℂ] X) :
    Dynamics.IsHypercyclic (generalizedShiftLp p T) ↔
      Dynamics.IsTopologicallyWeaklyMixing ⇑(generalizedShiftLp p T) := by
  have _ : TopologicalSpace.SeparableSpace (lp (fun _ : ℤ ↦ X) p) := lp.separableSpace hp
  refine ⟨fun hB ↦ ?_, fun hB ↦
    (Dynamics.isHypercyclic_iff_isTopologicallyTransitive (generalizedShiftLp p T)).mpr
      hB.isTopologicallyTransitive⟩
  exact (isTopologicallyWeaklyMixing_generalizedShiftLp_iff p hp T).mpr <|
    isTopologicallyWeaklyMixing_base_of_shift_transitive (fun z k ↦ z k)
      (lp.single (E := fun _ : ℤ ↦ X) p) (fun _ _ _ ↦ rfl) (fun _ _ _ ↦ rfl)
      (fun z k ↦ lp.norm_apply_le_norm (zero_lt_one.trans_le Fact.out).ne' z k)
      (fun k w ↦ lp.single_apply_self (E := fun _ : ℤ ↦ X) p k w)
      (fun {_k _m} w hmk ↦ lp.single_apply_ne (E := fun _ : ℤ ↦ X) p _ w hmk)
      (generalizedShiftLp_pow_apply p T) hB.isTopologicallyTransitive

/-- For a separable Banach space `X` and `1 ≤ p < ∞`, hypercyclicity of `generalizedShiftLp p T`,
weak mixing of `generalizedShiftLp p T`, and weak mixing of `T` are equivalent
(`[mp]`, Corollary 2.8). -/
theorem isHypercyclic_generalizedShiftLp_tfae
    [CompleteSpace X] [TopologicalSpace.SeparableSpace X]
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ⊤) (T : X →L[ℂ] X) :
    List.TFAE
      [Dynamics.IsHypercyclic (generalizedShiftLp p T),
       Dynamics.IsTopologicallyWeaklyMixing ⇑(generalizedShiftLp p T),
       Dynamics.IsTopologicallyWeaklyMixing ⇑T] := by
  tfae_have 1 ↔ 2 :=
    isHypercyclic_generalizedShiftLp_iff_isTopologicallyWeaklyMixing p hp T
  tfae_have 2 ↔ 3 := isTopologicallyWeaklyMixing_generalizedShiftLp_iff p hp T
  tfae_finish

/-- If `T` is topologically weakly mixing, then `generalizedShiftC0 T` is topologically weakly
mixing. -/
theorem isTopologicallyWeaklyMixing_generalizedShiftC0 {T : X →L[ℂ] X}
    (hT : Dynamics.IsTopologicallyWeaklyMixing ⇑T) :
    Dynamics.IsTopologicallyWeaklyMixing ⇑(generalizedShiftC0 T) :=
  isTopologicallyWeaklyMixing_of_shift_decomp (fun z k ↦ z k)
    (fun k ↦ C0DirectSum.single (𝕜 := ℂ) (X := fun _ : ℤ ↦ X) k)
    (fun z ↦ C0DirectSum.hasSum_single z)
    (fun k w ↦ (C0DirectSum.norm_single (𝕜 := ℂ) (X := fun _ : ℤ ↦ X) k w).le)
    (fun n m w ↦ generalizedShiftC0_pow_single T n m w) hT

/-- `generalizedShiftC0 T` is topologically weakly mixing iff `T` is topologically weakly mixing
(`[mp]`, Corollary 2.8). -/
theorem isTopologicallyWeaklyMixing_generalizedShiftC0_iff (T : X →L[ℂ] X) :
    Dynamics.IsTopologicallyWeaklyMixing ⇑(generalizedShiftC0 T) ↔
      Dynamics.IsTopologicallyWeaklyMixing ⇑T :=
  ⟨fun hB ↦ isTopologicallyWeaklyMixing_base_of_shift_transitive (fun z k ↦ z k)
    (fun k w ↦ C0DirectSum.single (𝕜 := ℂ) (X := fun _ : ℤ ↦ X) k w)
    (fun _ _ _ ↦ rfl) (fun _ _ _ ↦ rfl)
    (fun z k ↦ C0DirectSum.norm_apply_le_norm z k)
    (fun k w ↦ C0DirectSum.single_eq_same (𝕜 := ℂ) (X := fun _ : ℤ ↦ X) k w)
    (fun {_k _m} w hmk ↦ C0DirectSum.single_eq_of_ne (𝕜 := ℂ) (X := fun _ : ℤ ↦ X) hmk w)
    (generalizedShiftC0_pow_apply T) hB.isTopologicallyTransitive,
    isTopologicallyWeaklyMixing_generalizedShiftC0⟩

/-- For a separable Banach space `X`, `generalizedShiftC0 T` is hypercyclic iff it is
topologically weakly mixing (`[mp]`, Corollary 2.8). -/
theorem isHypercyclic_generalizedShiftC0_iff_isTopologicallyWeaklyMixing
    [CompleteSpace X] [TopologicalSpace.SeparableSpace X] (T : X →L[ℂ] X) :
    Dynamics.IsHypercyclic (generalizedShiftC0 T) ↔
      Dynamics.IsTopologicallyWeaklyMixing ⇑(generalizedShiftC0 T) := by
  have _ : TopologicalSpace.SeparableSpace (C0DirectSum ℂ (fun _ : ℤ ↦ X)) :=
    separableSpace_c0DirectSum_of_separable
  refine ⟨fun hB ↦ ?_, fun hB ↦
    (Dynamics.isHypercyclic_iff_isTopologicallyTransitive (generalizedShiftC0 T)).mpr
      hB.isTopologicallyTransitive⟩
  exact (isTopologicallyWeaklyMixing_generalizedShiftC0_iff T).mpr <|
    isTopologicallyWeaklyMixing_base_of_shift_transitive (fun z k ↦ z k)
      (fun k w ↦ C0DirectSum.single (𝕜 := ℂ) (X := fun _ : ℤ ↦ X) k w)
      (fun _ _ _ ↦ rfl) (fun _ _ _ ↦ rfl)
      (fun z k ↦ C0DirectSum.norm_apply_le_norm z k)
      (fun k w ↦ C0DirectSum.single_eq_same (𝕜 := ℂ) (X := fun _ : ℤ ↦ X) k w)
      (fun {_k _m} w hmk ↦ C0DirectSum.single_eq_of_ne (𝕜 := ℂ) (X := fun _ : ℤ ↦ X) hmk w)
      (generalizedShiftC0_pow_apply T) hB.isTopologicallyTransitive

/-- For a separable Banach space `X`, hypercyclicity of `generalizedShiftC0 T`, weak mixing of
`generalizedShiftC0 T`, and weak mixing of `T` are equivalent (`[mp]`, Corollary 2.8). -/
theorem isHypercyclic_generalizedShiftC0_tfae
    [CompleteSpace X] [TopologicalSpace.SeparableSpace X] (T : X →L[ℂ] X) :
    List.TFAE
      [Dynamics.IsHypercyclic (generalizedShiftC0 T),
       Dynamics.IsTopologicallyWeaklyMixing ⇑(generalizedShiftC0 T),
       Dynamics.IsTopologicallyWeaklyMixing ⇑T] := by
  tfae_have 1 ↔ 2 := isHypercyclic_generalizedShiftC0_iff_isTopologicallyWeaklyMixing T
  tfae_have 2 ↔ 3 := isTopologicallyWeaklyMixing_generalizedShiftC0_iff T
  tfae_finish

end GeneralizedShiftWeakMixing


end Papers.arxiv_2312_13934
