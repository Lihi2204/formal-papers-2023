module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Fominyh, "A method for finding a
   solution to the nonsmooth differential inclusion of a special structure", arXiv:2305.01781,
   https://arxiv.org/abs/2305.01781v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Papers.arxiv_2305_01781.InclusionProblem

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Topology

/-!
# Pointwise Superdifferentials of $\frac{1}{2} h^2(x, z)$ (`arXiv:2305.01781v1`, Sections 5–6)

Finite-maximum superdifferential calculus with the sign repair and counterexample for
Eq., sphere-maximizer uniqueness, Bonnans–Shapiro pointwise directional
derivatives, and pointwise superdifferentials of $\frac{1}{2} h_i^2(x, z)$ and
$\frac{1}{2} \|h(x, z)\|^2$.

## Main declarations

* `Papers.arxiv_2305_01781.activeMaxBranchSet`,
  `Papers.arxiv_2305_01781.errata_eq57_sign_counterexample`,
  `Papers.arxiv_2305_01781.hasSuperdiffAt_neg_scaled_max`,
  `Papers.arxiv_2305_01781.negAbsCoordSuperdiff`,
  `Papers.arxiv_2305_01781.hasSuperdiffAt_neg_scaled_abs_coord`: active branch set $R_{ij}(x)$,
  sign counterexample, and repaired finite-maximum and coordinate absolute-value rules.
* `Papers.arxiv_2305_01781.activePsiGeneral`,
  `Papers.arxiv_2305_01781.activePsiSpecial`,
  `Papers.arxiv_2305_01781.unique_argmax_ellGeneral_of_pos`: active sphere direction
  $\psi_i^*(x, z) \in S_1$ and uniqueness when $h_i(x, z) > 0$.
* `Papers.arxiv_2305_01781.halfHGeneralCoordSuperdiff`,
  `Papers.arxiv_2305_01781.halfHGeneralVecSuperdiff`,
  `Papers.arxiv_2305_01781.halfHSpecialCoordSuperdiff`,
  `Papers.arxiv_2305_01781.halfHSpecialVecSuperdiff`,
  `Papers.arxiv_2305_01781.hasSuperdiffAt_half_hGeneralCoord_sq`,
  `Papers.arxiv_2305_01781.rightDirDeriv_half_hGeneralCoord_sq`,
  `Papers.arxiv_2305_01781.hasSuperdiffAt_half_hGeneralVec_sq`,
  `Papers.arxiv_2305_01781.hasSuperdiffAt_half_hSpecialVec_sq`: pointwise superdifferentials
  and directional derivative.

## Source correspondence

* `template.tex:383–399`: Section 5 pointwise superdifferentials.
* `template.tex:461–539`: Section 6
  Bonnans–Shapiro analysis and general pointwise superdifferentials.

## Formalization Notes

* `template.tex:526` and `template.tex:475–481`: missing minus sign before
  $\overline a_{ij}$ (resp. $b$), disproved by `errata_eq57_sign_counterexample` and repaired in
  `hasSuperdiffAt_neg_scaled_max`.
-/

public section

open Filter Metric Set Topology
open scoped Pointwise RealInnerProductSpace

namespace Papers.arxiv_2305_01781

/-! ### Active branches, Eq. (5.7) sign counterexample, and finite-maximum rule -/

/-- Active branch index set $R_{ij}(x)$ attaining $\max_q f_{i, j, q}(x) \psi$. -/
def activeMaxBranchSet {n r : ℕ} {k : Fin r → ℕ} [∀ j, NeZero (k j)]
    (f : (i : Fin n) → (j : Fin r) → Fin (k j) → PhaseVec n → ℝ)
    (i : Fin n) (j : Fin r) (ψ : ℝ) (x : PhaseVec n) : Set (Fin (k j)) :=
  {p : Fin (k j) |
    f i j p x * ψ = Finset.univ.sup' Finset.univ_nonempty fun q : Fin (k j) ↦ f i j q x * ψ}

theorem activeMaxBranchSet_def {n r : ℕ} {k : Fin r → ℕ} [∀ j, NeZero (k j)]
    (f : (i : Fin n) → (j : Fin r) → Fin (k j) → PhaseVec n → ℝ)
    (i : Fin n) (j : Fin r) (ψ : ℝ) (x : PhaseVec n) :
    activeMaxBranchSet f i j ψ x = {p : Fin (k j) |
      f i j p x * ψ = Finset.univ.sup' Finset.univ_nonempty fun q ↦ f i j q x * ψ} := by rfl

@[simp]
theorem mem_activeMaxBranchSet_iff {n r : ℕ} {k : Fin r → ℕ} [∀ j, NeZero (k j)]
    {f : (i : Fin n) → (j : Fin r) → Fin (k j) → PhaseVec n → ℝ}
    {i : Fin n} {j : Fin r} {ψ : ℝ} {x : PhaseVec n} {p : Fin (k j)} :
    p ∈ activeMaxBranchSet f i j ψ x ↔
      f i j p x * ψ = Finset.univ.sup' Finset.univ_nonempty fun q ↦ f i j q x * ψ := by rfl

theorem activeMaxBranchSet_nonempty {n r : ℕ} {k : Fin r → ℕ} [∀ j, NeZero (k j)]
    (f : (i : Fin n) → (j : Fin r) → Fin (k j) → PhaseVec n → ℝ)
    (i : Fin n) (j : Fin r) (ψ : ℝ) (x : PhaseVec n) :
    (activeMaxBranchSet f i j ψ x).Nonempty := by
  obtain ⟨p, _, hp⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty fun q ↦ f i j q x * ψ
  exact ⟨p, hp.symm⟩

/-- Sign counterexample on `PhasePair 1` ($\overline a = 1$, $f(x) = x_0$, $\psi^* = 1$): the
un-negated singleton $\{(\mathbf{e}_0, 0)\}$ is not the superdifferential of $-x_0$ at $0$,
whereas the negated singleton $\{-(\mathbf{e}_0, 0)\}$ is. -/
theorem errata_eq57_sign_counterexample :
    ¬ HasSuperdiffAt
        (fun p : PhasePair 1 ↦ -(1 : ℝ) * max (phaseFst p 0 * 1) (phaseFst p 0 * 1))
        0 {mkPhasePair (phaseBasis 0) 0} ∧
      HasSuperdiffAt
        (fun p : PhasePair 1 ↦ -(1 : ℝ) * max (phaseFst p 0 * 1) (phaseFst p 0 * 1))
        0 {-mkPhasePair (phaseBasis 0) 0} := by
  let φ : PhasePair 1 → ℝ := fun p ↦ -(1 : ℝ) * max (phaseFst p 0 * 1) (phaseFst p 0 * 1)
  have hφ : φ = fun p ↦ ⟪-mkPhasePair (phaseBasis 0) 0, p⟫ := by
    ext p; rw [inner_phasePair]; simp [φ]
  have hpos : HasSuperdiffAt φ 0 {-mkPhasePair (phaseBasis 0) 0} := by
    have hf : HasFDerivAt φ
        (InnerProductSpace.toDual ℝ (PhasePair 1) (-mkPhasePair (phaseBasis 0) 0)) 0 := by
      rw [hφ]; exact (InnerProductSpace.toDual ℝ (PhasePair 1) _).hasFDerivAt
    simpa using hasSuperdiffAt_of_hasFDerivAt hf
  refine ⟨fun hbad ↦ ?_, hpos⟩
  have heq := hbad.unique hpos
  have hmem : mkPhasePair (phaseBasis (0 : Fin 1)) 0 =
      -mkPhasePair (phaseBasis (0 : Fin 1)) 0 :=
    mem_singleton_iff.mp (heq ▸ mem_singleton _)
  have h0 : phaseBasis (0 : Fin 1) = 0 := by
    have hf : phaseBasis (0 : Fin 1) = -phaseBasis (0 : Fin 1) := congrArg phaseFst hmem
    have hadd : phaseBasis (0 : Fin 1) + phaseBasis (0 : Fin 1) = 0 := by
      nth_rw 2 [hf]; exact add_neg_cancel _
    have h2 : (2 : ℝ) • phaseBasis (0 : Fin 1) = 0 := by rwa [two_smul]
    exact (smul_eq_zero.mp h2).resolve_left (by norm_num)
  let u : PhaseVec 1 := EuclideanSpace.single (0 : Fin 1) 1
  have hu0 : u 0 = 0 := by
    have hi := inner_phaseBasis_left (0 : Fin 1) u
    rw [h0, inner_zero_left] at hi
    exact hi.symm
  have hu1 : ⟪u, u⟫ = u 0 := by
    dsimp [u]
    simp
  have hne : u ≠ 0 := by
    intro hz
    have : EuclideanSpace.single (0 : Fin 1) (1 : ℝ) = 0 := hz
    have h1 := congrArg (fun x : PhaseVec 1 ↦ x 0) this
    simp [EuclideanSpace.single] at h1
  have hsq : ‖u‖ ^ 2 = 0 := by
    rw [← real_inner_self_eq_norm_sq, hu1, hu0]
  exact hne (norm_eq_zero.mp (sq_eq_zero_iff.mp hsq))

private lemma tendsto_finset_inf' {ι α : Type*} {s : Finset ι} (hs : s.Nonempty)
    {l : Filter α} {F : ι → α → ℝ} {v : ι → ℝ}
    (hF : ∀ i ∈ s, Tendsto (F i) l (𝓝 (v i))) :
    Tendsto (fun a ↦ s.inf' hs (fun i ↦ F i a)) l (𝓝 (s.inf' hs v)) := by
  classical
  induction hs using Finset.Nonempty.cons_induction with
  | singleton i => simpa using hF i (Finset.mem_singleton_self i)
  | cons i t hit hne ih =>
    simp only [Finset.inf'_cons hne]
    exact (hF i (Finset.mem_cons_self i t)).min
      (ih fun j hj ↦ hF j (Finset.mem_cons.mpr (Or.inr hj)))

/-- Superdifferential of $-a \max_q (g_q(x) \psi)$ on `PhasePair n` with the repaired
$-\overline a_{ij}$ sign. -/
theorem hasSuperdiffAt_neg_scaled_max {n K : ℕ} [NeZero K] {a : ℝ} (ha : 0 ≤ a)
    {g : Fin K → PhaseVec n → ℝ} {g' : Fin K → PhaseVec n →L[ℝ] ℝ} {x z : PhaseVec n}
    (hg : ∀ p : Fin K, HasFDerivAt (g p) (g' p) x) (ψ : ℝ) :
    HasSuperdiffAt
      (fun p : PhasePair n ↦
        -a * Finset.univ.sup' Finset.univ_nonempty fun q : Fin K ↦ g q (phaseFst p) * ψ)
      (mkPhasePair x z)
      (convexHull ℝ
        ((fun q : Fin K ↦
          mkPhasePair ((-a * ψ) • (InnerProductSpace.toDual ℝ (PhaseVec n)).symm (g' q)) 0) ''
          {q : Fin K |
            g q x * ψ = Finset.univ.sup' Finset.univ_nonempty fun r : Fin K ↦ g r x * ψ})) := by
  let M₀ : ℝ := Finset.univ.sup' Finset.univ_nonempty fun r : Fin K ↦ g r x * ψ
  let A_fin : Finset (Fin K) := Finset.univ.filter fun q : Fin K ↦ g q x * ψ = M₀
  have hA_ne : A_fin.Nonempty := by
    obtain ⟨q, hq, hqM⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty fun r ↦ g r x * ψ
    exact ⟨q, Finset.mem_filter.mpr ⟨hq, hqM.symm⟩⟩
  let w : Fin K → PhasePair n := fun q ↦
    mkPhasePair ((-a * ψ) • (InnerProductSpace.toDual ℝ (PhaseVec n)).symm (g' q)) 0
  have hA_coe : (A_fin : Set (Fin K)) = {q : Fin K | g q x * ψ = M₀} := by ext q; simp [A_fin]
  let S₀ : Set (PhasePair n) := w '' {q : Fin K | g q x * ψ = M₀}
  have hS_ne : S₀.Nonempty := by
    dsimp only [S₀]; rw [← hA_coe]; exact (Finset.coe_nonempty.mpr hA_ne).image w
  rw [hasSuperdiffAt_def]
  refine ⟨hS_ne.convexHull (𝕜 := ℝ), convex_convexHull ℝ S₀,
    (Set.toFinite S₀).isCompact_convexHull (𝕜 := ℝ), fun d ↦ ?_⟩
  let v : ℝ := A_fin.inf' hA_ne fun q ↦ ⟪w q, d⟫
  have hleast : IsLeast ((fun u : PhasePair n ↦ ⟪u, d⟫) '' convexHull ℝ S₀) v := by
    obtain ⟨q₀, hq₀, hq₀_eq⟩ := Finset.exists_mem_eq_inf' hA_ne fun q ↦ ⟪w q, d⟫
    refine ⟨⟨w q₀, subset_convexHull ℝ S₀ ⟨q₀, by rwa [← hA_coe], rfl⟩, hq₀_eq.symm⟩, ?_⟩
    rintro _ ⟨u, hu, rfl⟩
    have hH : Convex ℝ {u : PhasePair n | v ≤ ⟪u, d⟫} := by
      intro u₁ hu₁ u₂ hu₂ c₁ c₂ hc₁ hc₂ hsum
      change v ≤ ⟪c₁ • u₁ + c₂ • u₂, d⟫
      rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]
      have h1 := mul_le_mul_of_nonneg_left hu₁ hc₁
      have h2 := mul_le_mul_of_nonneg_left hu₂ hc₂
      have hv : v = c₁ * v + c₂ * v := by linear_combination -v * hsum
      linarith
    refine convexHull_min (fun _ hmem ↦ ?_) hH hu
    dsimp only [S₀] at hmem
    rcases hmem with ⟨q, hq, rfl⟩
    exact Finset.inf'_le (fun q ↦ ⟪w q, d⟫) (by rwa [← Finset.mem_coe, hA_coe])
  refine ⟨v, ?_, hleast⟩
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · have hv0 : v = 0 := by simp [v, w]
    rw [hv0, hasRightDirDerivAt_def]; simp
  · have hu_deriv : ∀ q : Fin K, HasDerivAt (fun α : ℝ ↦ g q (x + α • phaseFst d) * ψ)
        (g' q (phaseFst d) * ψ) 0 := fun q ↦ by
      have hline : HasDerivAt (fun α : ℝ ↦ x + α • phaseFst d) (phaseFst d) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (phaseFst d)).const_add x
      have hgx : HasFDerivAt (g q) (g' q) (x + (0 : ℝ) • phaseFst d) := by simpa using hg q
      exact (hgx.comp_hasDerivAt 0 hline).mul_const ψ
    obtain ⟨q₀, hq₀⟩ := id hA_ne
    have hq₀M : g q₀ x * ψ = M₀ := (Finset.mem_filter.mp hq₀).2
    have hinact : ∀ᶠ α : ℝ in 𝓝[>] 0, ∀ q : Fin K, q ∉ A_fin →
        g q (x + α • phaseFst d) * ψ < g q₀ (x + α • phaseFst d) * ψ := by
      rw [eventually_all]
      intro q
      by_cases hqA : q ∈ A_fin
      · exact Filter.Eventually.of_forall fun _ h ↦ (h hqA).elim
      · have hlt : g q x * ψ < g q₀ x * ψ := by
          rw [hq₀M]
          exact lt_of_le_of_ne (Finset.le_sup' (f := fun r ↦ g r x * ψ) (Finset.mem_univ q))
            fun heq ↦ hqA (Finset.mem_filter.mpr ⟨Finset.mem_univ q, heq⟩)
        have hcont_q : Tendsto (fun α : ℝ ↦ g q (x + α • phaseFst d) * ψ)
            (𝓝[>] 0) (𝓝 (g q x * ψ)) := by
          have hc := (hu_deriv q).continuousAt.tendsto
          rw [zero_smul, add_zero] at hc
          exact tendsto_nhdsWithin_of_tendsto_nhds hc
        have hcont_q₀ : Tendsto (fun α : ℝ ↦ g q₀ (x + α • phaseFst d) * ψ)
            (𝓝[>] 0) (𝓝 (g q₀ x * ψ)) := by
          have hc := (hu_deriv q₀).continuousAt.tendsto
          rw [zero_smul, add_zero] at hc
          exact tendsto_nhdsWithin_of_tendsto_nhds hc
        refine ((tendsto_order.mp (hcont_q₀.sub hcont_q)).1 0 (sub_pos.mpr hlt)).mono ?_
        intro _ h _; exact sub_pos.mp h
    have hev : (fun α : ℝ ↦ α⁻¹ *
        ((-a * Finset.univ.sup' Finset.univ_nonempty
            fun q : Fin K ↦ g q (phaseFst (mkPhasePair x z + α • d)) * ψ) -
          (-a * Finset.univ.sup' Finset.univ_nonempty
            fun q : Fin K ↦ g q (phaseFst (mkPhasePair x z)) * ψ))) =ᶠ[𝓝[>] 0]
        fun α : ℝ ↦ A_fin.inf' hA_ne
          fun q ↦ α⁻¹ * (-a * (g q (x + α • phaseFst d) * ψ - g q x * ψ)) := by
      filter_upwards [self_mem_nhdsWithin, hinact] with α (hα : 0 < α) hin
      simp only [phaseFst_add, phaseFst_mkPhasePair, phaseFst_smul]
      have hsup_eq : (Finset.univ.sup' Finset.univ_nonempty
          fun q : Fin K ↦ g q (x + α • phaseFst d) * ψ) =
          A_fin.sup' hA_ne fun q : Fin K ↦ g q (x + α • phaseFst d) * ψ := by
        refine le_antisymm (Finset.sup'_le _ _ fun q _ ↦ ?_)
          (Finset.sup'_le _ _ fun q _ ↦
            Finset.le_sup' (f := fun r ↦ g r (x + α • phaseFst d) * ψ) (Finset.mem_univ q))
        by_cases hqA : q ∈ A_fin
        · exact Finset.le_sup' (f := fun r ↦ g r (x + α • phaseFst d) * ψ) hqA
        · exact (hin q hqA).le.trans
            (Finset.le_sup' (f := fun r ↦ g r (x + α • phaseFst d) * ψ) hq₀)
      change α⁻¹ * (-a * (Finset.univ.sup' Finset.univ_nonempty
          fun q : Fin K ↦ g q (x + α • phaseFst d) * ψ) - (-a * M₀)) = _
      rw [hsup_eq]
      refine le_antisymm ?_ ?_
      · rw [Finset.le_inf'_iff]
        intro q hq
        have hle := Finset.le_sup' (f := fun r ↦ g r (x + α • phaseFst d) * ψ) hq
        rw [(Finset.mem_filter.mp hq).2]
        exact mul_le_mul_of_nonneg_left (by nlinarith) (inv_nonneg.mpr hα.le)
      · obtain ⟨q₁, hq₁, hq₁_eq⟩ :=
          Finset.exists_mem_eq_sup' hA_ne fun r ↦ g r (x + α • phaseFst d) * ψ
        refine (Finset.inf'_le _ hq₁).trans ?_
        have hq1M := (Finset.mem_filter.mp hq₁).2
        rw [← hq₁_eq, hq1M]; apply le_of_eq; ring
    rw [hasRightDirDerivAt_def, tendsto_congr' hev]
    refine tendsto_finset_inf' hA_ne fun q _ ↦ ?_
    have hw_inner : ⟪w q, d⟫ = -a * (g' q (phaseFst d) * ψ) := by
      dsimp only [w]; rw [inner_phasePair]; simp [real_inner_smul_left]; ring
    rw [hw_inner]
    have hsl := (hu_deriv q).hasDerivWithinAt (s := Ioi (0 : ℝ))
    rw [hasDerivWithinAt_iff_tendsto_slope' (by simp)] at hsl
    have hcongr : (fun α : ℝ ↦ α⁻¹ * (-a * (g q (x + α • phaseFst d) * ψ - g q x * ψ))) =
        fun α : ℝ ↦ -a * slope (fun β : ℝ ↦ g q (x + β • phaseFst d) * ψ) 0 α := by
      ext α; simp [slope_def_module]; ring
    rw [hcongr]; exact hsl.const_mul (-a)

/-- Pointwise superdifferential of $-a |x_j| |\psi|$ on `PhasePair n`. -/
noncomputable def negAbsCoordSuperdiff {n : ℕ} (a : ℝ) (j : Fin n) (ψ : ℝ)
    (x : PhaseVec n) : Set (PhasePair n) :=
  if 0 < x j then {(-a * |ψ|) • mkPhasePair (phaseBasis j) 0}
  else if x j < 0 then {(a * |ψ|) • mkPhasePair (phaseBasis j) 0}
  else convexHull ℝ
    {(-a * |ψ|) • mkPhasePair (phaseBasis j) 0, (a * |ψ|) • mkPhasePair (phaseBasis j) 0}

theorem negAbsCoordSuperdiff_def {n : ℕ} (a : ℝ) (j : Fin n) (ψ : ℝ) (x : PhaseVec n) :
    negAbsCoordSuperdiff a j ψ x =
      if 0 < x j then {(-a * |ψ|) • mkPhasePair (phaseBasis j) 0}
      else if x j < 0 then {(a * |ψ|) • mkPhasePair (phaseBasis j) 0}
      else convexHull ℝ
        {(-a * |ψ|) • mkPhasePair (phaseBasis j) 0,
          (a * |ψ|) • mkPhasePair (phaseBasis j) 0} := by rfl

/-- Fréchet derivative of `specialBranchFun n j p` at any $x \in \mathbb{R}^n$. -/
theorem hasFDerivAt_specialBranchFun {n : ℕ} (j : Fin n) (p : Fin 2) (x : PhaseVec n) :
    HasFDerivAt (specialBranchFun n j p)
      (if p = 0 then (EuclideanSpace.proj j : PhaseVec n →L[ℝ] ℝ)
       else -(EuclideanSpace.proj j : PhaseVec n →L[ℝ] ℝ)) x := by
  rw [specialBranchFun_def]
  fin_cases p
  · simpa using (EuclideanSpace.proj j : PhaseVec n →L[ℝ] ℝ).hasFDerivAt (x := x)
  · have hneg : HasFDerivAt (fun y : PhaseVec n ↦ -y j)
        (-(EuclideanSpace.proj j : PhaseVec n →L[ℝ] ℝ)) x :=
      ((EuclideanSpace.proj j : PhaseVec n →L[ℝ] ℝ).hasFDerivAt (x := x)).neg
    simpa using hneg

private lemma toDual_symm_proj {n : ℕ} (j : Fin n) :
    (InnerProductSpace.toDual ℝ (PhaseVec n)).symm (EuclideanSpace.proj j) = phaseBasis j := by
  apply ext_inner_right ℝ; intro y; simp

private lemma specialBranchFun_conv_eq {n : ℕ} (a : ℝ) (j : Fin n) (ψ : ℝ) (hψ : |ψ| = 1)
    (x : PhaseVec n) :
    convexHull ℝ
      ((fun p : Fin 2 ↦
        mkPhasePair
          ((-a * ψ) •
            (InnerProductSpace.toDual ℝ (PhaseVec n)).symm (fderiv ℝ (specialBranchFun n j p) x))
          0) '' activeMaxBranchSet (fun _ ↦ specialBranchFun n) j j ψ x) =
      negAbsCoordSuperdiff a j ψ x := by
  have hw0 : mkPhasePair
      ((-a * ψ) • (InnerProductSpace.toDual ℝ (PhaseVec n)).symm
        (fderiv ℝ (specialBranchFun n j 0) x)) 0 = (-a * ψ) • mkPhasePair (phaseBasis j) 0 := by
    rw [(hasFDerivAt_specialBranchFun j 0 x).fderiv]
    simp only [↓reduceIte, toDual_symm_proj]
    apply phasePair_ext <;> simp
  have hw1 : mkPhasePair
      ((-a * ψ) • (InnerProductSpace.toDual ℝ (PhaseVec n)).symm
        (fderiv ℝ (specialBranchFun n j 1) x)) 0 = (a * ψ) • mkPhasePair (phaseBasis j) 0 := by
    rw [(hasFDerivAt_specialBranchFun j 1 x).fderiv]
    simp only [one_ne_zero, ↓reduceIte, map_neg, toDual_symm_proj, smul_neg]
    apply phasePair_ext <;> simp [neg_smul]
  have hsup : (Finset.univ.sup' Finset.univ_nonempty
      fun q : Fin 2 ↦ specialBranchFun n j q x * ψ) = |x j| := by
    have hle : (Finset.univ.sup' Finset.univ_nonempty
        fun q : Fin 2 ↦ specialBranchFun n j q x * ψ) = max (x j * ψ) (-x j * ψ) := by
      refine le_antisymm (Finset.sup'_le _ _ fun q _ ↦ ?_) (max_le ?_ ?_)
      · fin_cases q <;> simp [specialBranchFun_apply]
      · have h := Finset.le_sup' (f := fun q : Fin 2 ↦ specialBranchFun n j q x * ψ)
          (Finset.mem_univ (0 : Fin 2))
        simpa only [specialBranchFun_apply, ↓reduceIte] using h
      · have h := Finset.le_sup' (f := fun q : Fin 2 ↦ specialBranchFun n j q x * ψ)
          (Finset.mem_univ (1 : Fin 2))
        simpa only [specialBranchFun_apply, one_ne_zero, ↓reduceIte] using h
    rw [hle, neg_mul, ← abs_eq_max_neg, abs_mul, hψ, mul_one]
  rcases (abs_eq (zero_le_one' ℝ)).mp hψ with rfl | rfl
  · rcases lt_trichotomy 0 (x j) with hpos | hzero | hneg
    · have hact : activeMaxBranchSet (fun _ ↦ specialBranchFun n) j j 1 x = {0} := by
        ext p; rw [mem_activeMaxBranchSet_iff, hsup, abs_of_pos hpos, mem_singleton_iff]
        fin_cases p
        · simp [specialBranchFun_apply]
        · constructor
          · intro h; rw [specialBranchFun_apply] at h; simp at h; linarith
          · intro h; cases h
      rw [hact, image_singleton, hw0, convexHull_singleton, negAbsCoordSuperdiff_def,
        ite_eq_left_iff.mpr fun h ↦ (h hpos).elim, hψ]
    · have hx0 : x j = 0 := hzero.symm
      have hact : activeMaxBranchSet (fun _ ↦ specialBranchFun n) j j 1 x = {0, 1} := by
        ext p; rw [mem_activeMaxBranchSet_iff, hsup, hx0, abs_zero]
        fin_cases p <;> simp [specialBranchFun_apply, hx0]
      rw [hact, image_pair, hw0, hw1, negAbsCoordSuperdiff_def, hx0, hψ]; simp
    · have hact : activeMaxBranchSet (fun _ ↦ specialBranchFun n) j j 1 x = {1} := by
        ext p; rw [mem_activeMaxBranchSet_iff, hsup, abs_of_neg hneg, mem_singleton_iff]
        fin_cases p
        · constructor
          · intro h; rw [specialBranchFun_apply] at h; simp at h; linarith
          · intro h; cases h
        · simp [specialBranchFun_apply]
      rw [hact, image_singleton, hw1, convexHull_singleton, negAbsCoordSuperdiff_def,
        ite_eq_right_iff.mpr fun h ↦ (hneg.not_gt h).elim,
        ite_eq_left_iff.mpr fun h ↦ (h hneg).elim, hψ]
  · have hψ1 : |(-1 : ℝ)| = 1 := by norm_num
    rcases lt_trichotomy 0 (x j) with hpos | hzero | hneg
    · have hact : activeMaxBranchSet (fun _ ↦ specialBranchFun n) j j (-1) x = {1} := by
        ext p; rw [mem_activeMaxBranchSet_iff, hsup, abs_of_pos hpos, mem_singleton_iff]
        fin_cases p
        · constructor
          · intro h; rw [specialBranchFun_apply] at h; simp at h; linarith
          · intro h; cases h
        · simp [specialBranchFun_apply]
      rw [hact, image_singleton, hw1, convexHull_singleton, negAbsCoordSuperdiff_def,
        ite_eq_left_iff.mpr fun h ↦ (h hpos).elim, hψ1]; ring_nf
    · have hx0 : x j = 0 := hzero.symm
      have hact : activeMaxBranchSet (fun _ ↦ specialBranchFun n) j j (-1) x = {0, 1} := by
        ext p; rw [mem_activeMaxBranchSet_iff, hsup, hx0, abs_zero]
        fin_cases p <;> simp [specialBranchFun_apply, hx0]
      rw [hact, image_pair, hw0, hw1, negAbsCoordSuperdiff_def, hx0, hψ1]
      simp [Set.pair_comm]
    · have hact : activeMaxBranchSet (fun _ ↦ specialBranchFun n) j j (-1) x = {0} := by
        ext p; rw [mem_activeMaxBranchSet_iff, hsup, abs_of_neg hneg, mem_singleton_iff]
        fin_cases p
        · simp [specialBranchFun_apply]
        · constructor
          · intro h; rw [specialBranchFun_apply] at h; simp at h; linarith
          · intro h; cases h
      rw [hact, image_singleton, hw0, convexHull_singleton, negAbsCoordSuperdiff_def,
        ite_eq_right_iff.mpr fun h ↦ (hneg.not_gt h).elim,
        ite_eq_left_iff.mpr fun h ↦ (h hneg).elim, hψ1]; ring_nf

/-- Coordinate absolute-value superdifferential rule for $-a |x_j| |\psi|$ on `PhasePair n`. -/
theorem hasSuperdiffAt_neg_scaled_abs_coord {n : ℕ} {a : ℝ} (ha : 0 ≤ a)
    (j : Fin n) (ψ : ℝ) (x z : PhaseVec n) :
    HasSuperdiffAt (fun p : PhasePair n ↦ -a * |phaseFst p j| * |ψ|) (mkPhasePair x z)
      (negAbsCoordSuperdiff a j ψ x) := by
  by_cases hψ0 : ψ = 0
  · subst hψ0
    have hset : negAbsCoordSuperdiff a j 0 x = {0} := by
      rw [negAbsCoordSuperdiff_def]; split_ifs <;> simp
    rw [hset, hasSuperdiffAt_def]
    refine ⟨singleton_nonempty 0, convex_singleton 0, isCompact_singleton, fun d ↦
      ⟨0, by simpa using HasRightDirDerivAt.const 0 (mkPhasePair x z) d,
        by simp [IsLeast, lowerBounds]⟩⟩
  · have h1 := hasSuperdiffAt_neg_scaled_max (ha := mul_nonneg ha (abs_nonneg ψ))
      (g := specialBranchFun n j)
      (g' := fun p ↦ if p = 0 then (EuclideanSpace.proj j : PhaseVec n →L[ℝ] ℝ)
        else -(EuclideanSpace.proj j : PhaseVec n →L[ℝ] ℝ))
      (x := x) (z := z) (fun p ↦ hasFDerivAt_specialBranchFun j p x) 1
    have hfn : (fun p : PhasePair n ↦
        -(a * |ψ|) * Finset.univ.sup' Finset.univ_nonempty
          fun q : Fin 2 ↦ specialBranchFun n j q (phaseFst p) * 1) =
        fun p : PhasePair n ↦ -a * |phaseFst p j| * |ψ| := by
      ext p
      have hsup : (Finset.univ.sup' Finset.univ_nonempty
          fun q : Fin 2 ↦ specialBranchFun n j q (phaseFst p) * 1) = |phaseFst p j| := by
        refine le_antisymm (Finset.sup'_le _ _ fun q _ ↦ ?_) ?_
        · fin_cases q <;> simp [specialBranchFun_apply, le_abs_self, neg_le_abs]
        · rw [abs_eq_max_neg]
          refine max_le ?_ ?_
          · have h := Finset.le_sup' (f := fun q : Fin 2 ↦ specialBranchFun n j q (phaseFst p) * 1)
              (Finset.mem_univ (0 : Fin 2))
            simpa only [specialBranchFun_apply, ↓reduceIte, mul_one] using h
          · have h := Finset.le_sup' (f := fun q : Fin 2 ↦ specialBranchFun n j q (phaseFst p) * 1)
              (Finset.mem_univ (1 : Fin 2))
            simpa only [specialBranchFun_apply, one_ne_zero, ↓reduceIte, mul_one] using h
      rw [hsup]; ring
    have hset := specialBranchFun_conv_eq (a * |ψ|) j 1 (by norm_num) x
    have hset2 : negAbsCoordSuperdiff (a * |ψ|) j 1 x = negAbsCoordSuperdiff a j ψ x := by
      simp [negAbsCoordSuperdiff_def]
    have himg : ((fun q : Fin 2 ↦ mkPhasePair ((-(a * |ψ|) * 1) •
        (InnerProductSpace.toDual ℝ (PhaseVec n)).symm
          (if q = 0 then (EuclideanSpace.proj j : PhaseVec n →L[ℝ] ℝ)
           else -(EuclideanSpace.proj j : PhaseVec n →L[ℝ] ℝ))) 0) ''
        {q : Fin 2 | specialBranchFun n j q x * 1 = Finset.univ.sup' Finset.univ_nonempty
          fun r : Fin 2 ↦ specialBranchFun n j r x * 1}) =
        ((fun p : Fin 2 ↦ mkPhasePair ((-(a * |ψ|) * 1) •
          (InnerProductSpace.toDual ℝ (PhaseVec n)).symm (fderiv ℝ (specialBranchFun n j p) x))
          0) '' activeMaxBranchSet (fun _ ↦ specialBranchFun n) j j 1 x) := by
      refine image_congr fun q _ ↦ ?_
      rw [(hasFDerivAt_specialBranchFun j q x).fderiv]
    rwa [hfn, himg, hset, hset2] at h1

/-! ### Active sphere maximizer and pointwise $\frac{1}{2} h^2(x, z)$ superdifferentials -/

/-- Active sphere direction $\psi_i^*(x, z) \in S_1$ in the general Section 6 setting. -/
noncomputable def activePsiGeneral {n r : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (k : Fin r → ℕ) [∀ j, NeZero (k j)] (aBar : Fin n → Fin r → ℝ)
    (f : (i : Fin n) → (j : Fin r) → Fin (k j) → PhaseVec n → ℝ)
    (i : Fin n) (x z : PhaseVec n) : ℝ :=
  if 0 < ellGeneral A k aBar f i 1 x z then 1 else -1

/-- Active sphere direction $\psi_i^*(x, z) \in S_1$ in the special Section 3–5 setting. -/
noncomputable def activePsiSpecial {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (aBar : Fin n → ℝ) (i : Fin n) (x z : PhaseVec n) : ℝ :=
  if 0 < ellSpecial A aBar i 1 x z then 1 else -1

theorem activePsiGeneral_def {n r : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (k : Fin r → ℕ) [∀ j, NeZero (k j)] (aBar : Fin n → Fin r → ℝ)
    (f : (i : Fin n) → (j : Fin r) → Fin (k j) → PhaseVec n → ℝ)
    (i : Fin n) (x z : PhaseVec n) :
    activePsiGeneral A k aBar f i x z =
      if 0 < ellGeneral A k aBar f i 1 x z then 1 else -1 := by rfl

@[simp]
theorem abs_activePsiGeneral {n r : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (k : Fin r → ℕ) [∀ j, NeZero (k j)] (aBar : Fin n → Fin r → ℝ)
    (f : (i : Fin n) → (j : Fin r) → Fin (k j) → PhaseVec n → ℝ)
    (i : Fin n) (x z : PhaseVec n) :
    |activePsiGeneral A k aBar f i x z| = 1 := by
  dsimp [activePsiGeneral]; split_ifs <;> norm_num

@[simp]
theorem activePsiGeneral_specialBranchFun {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (aBar : Fin n → ℝ) (i : Fin n) (x z : PhaseVec n) :
    activePsiGeneral A (fun _ : Fin n ↦ 2) (fun i _ ↦ aBar i) (fun _ ↦ specialBranchFun n)
        i x z = activePsiSpecial A aBar i x z := by
  simp [activePsiGeneral, activePsiSpecial]

private lemma ellGeneral_sum_nonpos {n r : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (k : Fin r → ℕ) [∀ j, NeZero (k j)] {aBar : Fin n → Fin r → ℝ}
    (f : (i : Fin n) → (j : Fin r) → Fin (k j) → PhaseVec n → ℝ)
    {i : Fin n} (ha : ∀ j, 0 ≤ aBar i j) (x z : PhaseVec n) :
    ellGeneral A k aBar f i 1 x z + ellGeneral A k aBar f i (-1) x z ≤ 0 := by
  have hsup : 0 ≤ ∑ j : Fin r, aBar i j *
      ((Finset.univ.sup' Finset.univ_nonempty fun p : Fin (k j) ↦ f i j p x * 1) +
        Finset.univ.sup' Finset.univ_nonempty fun p : Fin (k j) ↦ f i j p x * (-1)) := by
    refine Finset.sum_nonneg fun j _ ↦ mul_nonneg (ha j) ?_
    have h1 := Finset.le_sup' (f := fun p : Fin (k j) ↦ f i j p x * 1)
      (Finset.mem_univ (0 : Fin (k j)))
    have h2 := Finset.le_sup' (f := fun p : Fin (k j) ↦ f i j p x * (-1))
      (Finset.mem_univ (0 : Fin (k j)))
    linarith
  have heq : ellGeneral A k aBar f i 1 x z + ellGeneral A k aBar f i (-1) x z =
      -(∑ j : Fin r, aBar i j *
        ((Finset.univ.sup' Finset.univ_nonempty fun p : Fin (k j) ↦ f i j p x * 1) +
          Finset.univ.sup' Finset.univ_nonempty fun p : Fin (k j) ↦ f i j p x * (-1))) := by
    simp only [ellGeneral_def, generalSupportCoord_def, mul_add]
    rw [Finset.sum_add_distrib]; ring
  linarith

/-- Uniqueness of the maximizer $\psi_i^*(x, z) \in S_1$ of $\ell_i(\cdot, x, z)$ whenever
$h_i(x, z) > 0$ and $\overline a_{ij} \ge 0$. -/
theorem unique_argmax_ellGeneral_of_pos {n r : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (k : Fin r → ℕ) [∀ j, NeZero (k j)] {aBar : Fin n → Fin r → ℝ}
    (f : (i : Fin n) → (j : Fin r) → Fin (k j) → PhaseVec n → ℝ)
    {i : Fin n} (ha : ∀ j, 0 ≤ aBar i j) {x z : PhaseVec n}
    (hpos : 0 < hGeneralCoord A k aBar f i x z) :
    {ψ ∈ Metric.sphere (0 : ℝ) 1 |
      ellGeneral A k aBar f i ψ x z = hGeneralCoord A k aBar f i x z} =
      {activePsiGeneral A k aBar f i x z} := by
  have hsum := ellGeneral_sum_nonpos A k f ha x z
  ext ψ; rw [unitSphere_real_eq]
  simp only [mem_ofPred_eq, mem_insert_iff, mem_singleton_iff, activePsiGeneral_def,
    hGeneralCoord_def]
  by_cases h1 : 0 < ellGeneral A k aBar f i 1 x z
  · rw [ite_eq_left_iff.mpr fun h ↦ (h h1).elim]
    have hm1 : ellGeneral A k aBar f i (-1) x z < ellGeneral A k aBar f i 1 x z := by linarith
    have hmax : max 0 (max (ellGeneral A k aBar f i 1 x z) (ellGeneral A k aBar f i (-1) x z)) =
        ellGeneral A k aBar f i 1 x z := by
      rw [max_eq_left hm1.le, max_eq_right h1.le]
    rw [hmax]
    exact ⟨fun ⟨hψ, heq⟩ ↦ hψ.resolve_left fun h ↦ by subst h; linarith,
      fun h ↦ by subst h; exact ⟨Or.inr rfl, rfl⟩⟩
  · rw [ite_eq_right_iff.mpr fun h ↦ (h1 h).elim]
    have h1_le : ellGeneral A k aBar f i 1 x z ≤ 0 := not_lt.mp h1
    have hm1_pos : 0 < ellGeneral A k aBar f i (-1) x z := by
      rw [hGeneralCoord_def] at hpos
      rcases lt_max_iff.mp hpos with h | h
      · exact (lt_irrefl 0 h).elim
      · exact (lt_max_iff.mp h).resolve_left h1
    have hmax : max 0 (max (ellGeneral A k aBar f i 1 x z) (ellGeneral A k aBar f i (-1) x z)) =
        ellGeneral A k aBar f i (-1) x z := by
      rw [max_eq_right (h1_le.trans hm1_pos.le), max_eq_right hm1_pos.le]
    rw [hmax]
    exact ⟨fun ⟨hψ, heq⟩ ↦ hψ.resolve_right fun h ↦ by subst h; linarith,
      fun h ↦ by subst h; exact ⟨Or.inl rfl, rfl⟩⟩

/-- Pointwise superdifferential of $\frac{1}{2} h_i^2(x, z)$ in the general Section 6 setting. -/
noncomputable def halfHGeneralCoordSuperdiff {n r : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (k : Fin r → ℕ) [∀ j, NeZero (k j)] (aBar : Fin n → Fin r → ℝ)
    (f : (i : Fin n) → (j : Fin r) → Fin (k j) → PhaseVec n → ℝ)
    (i : Fin n) (x z : PhaseVec n) : Set (PhasePair n) :=
  let h := hGeneralCoord A k aBar f i x z
  let ψ := activePsiGeneral A k aBar f i x z
  if 0 < h then
    h • ({ψ • mkPhasePair 0 (phaseBasis i) - ψ • mkPhasePair (matrixRowVec A i) 0} +
      ∑ j : Fin r,
        convexHull ℝ
          ((fun p : Fin (k j) ↦
            mkPhasePair
              ((-aBar i j * ψ) •
                (InnerProductSpace.toDual ℝ (PhaseVec n)).symm (fderiv ℝ (f i j p) x))
              0) '' activeMaxBranchSet f i j ψ x))
  else {0}

theorem halfHGeneralCoordSuperdiff_def {n r : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (k : Fin r → ℕ) [∀ j, NeZero (k j)] (aBar : Fin n → Fin r → ℝ)
    (f : (i : Fin n) → (j : Fin r) → Fin (k j) → PhaseVec n → ℝ)
    (i : Fin n) (x z : PhaseVec n) :
    halfHGeneralCoordSuperdiff A k aBar f i x z =
      let h := hGeneralCoord A k aBar f i x z
      let ψ := activePsiGeneral A k aBar f i x z
      if 0 < h then
        h • ({ψ • mkPhasePair 0 (phaseBasis i) - ψ • mkPhasePair (matrixRowVec A i) 0} +
          ∑ j : Fin r,
            convexHull ℝ
              ((fun p : Fin (k j) ↦
                mkPhasePair
                  ((-aBar i j * ψ) •
                    (InnerProductSpace.toDual ℝ (PhaseVec n)).symm (fderiv ℝ (f i j p) x))
                  0) '' activeMaxBranchSet f i j ψ x))
      else {0} := by rfl

/-- Pointwise superdifferential of $\frac{1}{2} \|h(x, z)\|^2$ in the general Section 6 setting. -/
noncomputable def halfHGeneralVecSuperdiff {n r : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (k : Fin r → ℕ) [∀ j, NeZero (k j)] (aBar : Fin n → Fin r → ℝ)
    (f : (i : Fin n) → (j : Fin r) → Fin (k j) → PhaseVec n → ℝ)
    (x z : PhaseVec n) : Set (PhasePair n) :=
  ∑ i : Fin n, halfHGeneralCoordSuperdiff A k aBar f i x z

theorem halfHGeneralVecSuperdiff_def {n r : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (k : Fin r → ℕ) [∀ j, NeZero (k j)] (aBar : Fin n → Fin r → ℝ)
    (f : (i : Fin n) → (j : Fin r) → Fin (k j) → PhaseVec n → ℝ)
    (x z : PhaseVec n) :
    halfHGeneralVecSuperdiff A k aBar f x z =
      ∑ i : Fin n, halfHGeneralCoordSuperdiff A k aBar f i x z := by rfl

/-- Pointwise superdifferential of $\frac{1}{2} h_i^2(x, z)$ in the special Section 3–5 setting. -/
noncomputable def halfHSpecialCoordSuperdiff {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (aBar : Fin n → ℝ) (i : Fin n) (x z : PhaseVec n) : Set (PhasePair n) :=
  let h := hSpecialCoord A aBar i x z
  let ψ := activePsiSpecial A aBar i x z
  if 0 < h then
    h • ({ψ • mkPhasePair 0 (phaseBasis i) - ψ • mkPhasePair (matrixRowVec A i) 0} +
      ∑ j : Fin n, negAbsCoordSuperdiff (aBar i) j ψ x)
  else {0}

/-- Pointwise superdifferential of $\frac{1}{2} \|h(x, z)\|^2$ in the special Section 3–5
setting. -/
noncomputable def halfHSpecialVecSuperdiff {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (aBar : Fin n → ℝ) (x z : PhaseVec n) : Set (PhasePair n) :=
  ∑ i : Fin n, halfHSpecialCoordSuperdiff A aBar i x z

@[simp]
theorem halfHGeneralCoordSuperdiff_specialBranchFun {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (aBar : Fin n → ℝ) (i : Fin n) (x z : PhaseVec n) :
    halfHGeneralCoordSuperdiff A (fun _ : Fin n ↦ 2) (fun i _ ↦ aBar i)
        (fun _ ↦ specialBranchFun n) i x z =
      halfHSpecialCoordSuperdiff A aBar i x z := by
  have hψ : |activePsiSpecial A aBar i x z| = 1 := by
    simpa [activePsiGeneral_specialBranchFun] using
      abs_activePsiGeneral A (fun _ : Fin n ↦ 2) (fun i _ ↦ aBar i) (fun _ ↦ specialBranchFun n)
        i x z
  simp only [halfHGeneralCoordSuperdiff, halfHSpecialCoordSuperdiff,
    hGeneralCoord_specialBranchFun, activePsiGeneral_specialBranchFun]
  split_ifs with hpos
  · congr 2
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    exact specialBranchFun_conv_eq (aBar i) j (activePsiSpecial A aBar i x z) hψ x
  · rfl

@[simp]
theorem halfHGeneralVecSuperdiff_specialBranchFun {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (aBar : Fin n → ℝ) (x z : PhaseVec n) :
    halfHGeneralVecSuperdiff A (fun _ : Fin n ↦ 2) (fun i _ ↦ aBar i)
        (fun _ ↦ specialBranchFun n) x z =
      halfHSpecialVecSuperdiff A aBar x z := by
  simp [halfHGeneralVecSuperdiff, halfHSpecialVecSuperdiff]

private lemma hasSuperdiffAt_congr_nhds {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {h₁ h₂ : E → ℝ} {x : E} {D : Set E} (heq : h₁ =ᶠ[𝓝 x] h₂) (hh₁ : HasSuperdiffAt h₁ x D) :
    HasSuperdiffAt h₂ x D := by
  rw [hasSuperdiffAt_def] at hh₁ ⊢
  refine ⟨hh₁.1, hh₁.2.1, hh₁.2.2.1, fun d ↦ ?_⟩
  obtain ⟨v, hd, hl⟩ := hh₁.2.2.2 d
  refine ⟨v, ?_, hl⟩
  rw [hasRightDirDerivAt_def] at hd ⊢
  have hcont : Tendsto (fun α : ℝ ↦ x + α • d) (𝓝 0) (𝓝 x) := by
    simpa using tendsto_const_nhds.add ((continuous_id.tendsto (0 : ℝ)).smul_const d)
  have hev : ∀ᶠ α : ℝ in 𝓝[>] 0, h₁ (x + α • d) = h₂ (x + α • d) :=
    tendsto_nhdsWithin_of_tendsto_nhds hcont heq
  have hx0 : h₁ x = h₂ x := heq.self_of_nhds
  exact hd.congr' (by filter_upwards [hev] with α hα; rw [hα, hx0])

private lemma hasSuperdiffAt_ellGeneral {n r : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (k : Fin r → ℕ) [∀ j, NeZero (k j)] {aBar : Fin n → Fin r → ℝ}
    {f : (i : Fin n) → (j : Fin r) → Fin (k j) → PhaseVec n → ℝ}
    {i : Fin n} (ha : ∀ j, 0 ≤ aBar i j) {x : PhaseVec n}
    (hf : ∀ j p, DifferentiableAt ℝ (f i j p) x) (z : PhaseVec n) (ψ : ℝ) :
    HasSuperdiffAt
      (fun p : PhasePair n ↦ ellGeneral A k aBar f i ψ (phaseFst p) (phaseSnd p))
      (mkPhasePair x z)
      ({ψ • mkPhasePair 0 (phaseBasis i) - ψ • mkPhasePair (matrixRowVec A i) 0} +
        ∑ j : Fin r,
          convexHull ℝ
            ((fun p : Fin (k j) ↦
              mkPhasePair
                ((-aBar i j * ψ) •
                  (InnerProductSpace.toDual ℝ (PhaseVec n)).symm (fderiv ℝ (f i j p) x))
                0) '' activeMaxBranchSet f i j ψ x)) := by
  let w₀ : PhasePair n := ψ • mkPhasePair 0 (phaseBasis i) - ψ • mkPhasePair (matrixRowVec A i) 0
  have hlin_fn : (fun p : PhasePair n ↦
      phaseSnd p i * ψ - ψ * matrixRowDot A i (phaseFst p)) = fun p ↦ ⟪w₀, p⟫ := by
    ext p; dsimp only [w₀]
    rw [inner_sub_left, real_inner_smul_left, real_inner_smul_left,
      inner_phasePair, inner_phasePair]
    simp; ring
  have hlin : HasSuperdiffAt
      (fun p : PhasePair n ↦ phaseSnd p i * ψ - ψ * matrixRowDot A i (phaseFst p))
      (mkPhasePair x z) {w₀} := by
    have hlin' :
        HasSuperdiffAt (fun p : PhasePair n ↦ ⟪w₀, p⟫) (mkPhasePair x z) {w₀} := by
      have hfd := (InnerProductSpace.toDual ℝ (PhasePair n) w₀).hasFDerivAt (x := mkPhasePair x z)
      have hs := hasSuperdiffAt_of_hasFDerivAt hfd
      rw [LinearIsometryEquiv.symm_apply_apply] at hs
      convert hs using 1
      ext p; simp
    rwa [← hlin_fn] at hlin'
  have hsum := hasSuperdiffAt_sum (Finset.univ : Finset (Fin r))
    (h := fun j (p : PhasePair n) ↦
      -aBar i j * Finset.univ.sup' Finset.univ_nonempty fun q : Fin (k j) ↦
        f i j q (phaseFst p) * ψ)
    (x := mkPhasePair x z)
    fun j _ ↦ hasSuperdiffAt_neg_scaled_max (ha j) (fun q ↦ (hf j q).hasFDerivAt) ψ
  have heq : (fun p : PhasePair n ↦ ellGeneral A k aBar f i ψ (phaseFst p) (phaseSnd p)) =
      fun p : PhasePair n ↦ (phaseSnd p i * ψ - ψ * matrixRowDot A i (phaseFst p)) +
        ∑ j : Fin r, -aBar i j * Finset.univ.sup' Finset.univ_nonempty
          fun q : Fin (k j) ↦ f i j q (phaseFst p) * ψ := by
    ext p
    simp only [ellGeneral_def, generalSupportCoord_def, neg_mul, Finset.sum_neg_distrib]
    ring
  rw [heq]; exact hlin.add hsum

private lemma continuousAt_finset_sum_aux {ι α : Type*} [TopologicalSpace α] (s : Finset ι)
    {g : ι → α → ℝ} {a : α} (hg : ∀ i ∈ s, ContinuousAt (g i) a) :
    ContinuousAt (fun x ↦ ∑ i ∈ s, g i x) a := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuousAt_const
  | insert i s his ih =>
    simp_rw [Finset.sum_insert his]
    exact (hg i (Finset.mem_insert_self i s)).add (ih fun j hj ↦ hg j (Finset.mem_insert_of_mem hj))

private lemma continuousAt_ellGeneral {n r : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (k : Fin r → ℕ) [∀ j, NeZero (k j)] (aBar : Fin n → Fin r → ℝ)
    {f : (i : Fin n) → (j : Fin r) → Fin (k j) → PhaseVec n → ℝ}
    {i : Fin n} {x : PhaseVec n} (hf : ∀ j p, ContinuousAt (f i j p) x)
    (z : PhaseVec n) (ψ : ℝ) :
    ContinuousAt (fun p : PhasePair n ↦ ellGeneral A k aBar f i ψ (phaseFst p) (phaseSnd p))
      (mkPhasePair x z) := by
  have hfst : Continuous fun p : PhasePair n ↦ phaseFst p :=
    (ContinuousLinearMap.fst ℝ _ _).continuous.comp
      (WithLp.prodContinuousLinearEquiv 2 ℝ (PhaseVec n) (PhaseVec n)).continuous
  have hsnd : Continuous fun p : PhasePair n ↦ phaseSnd p :=
    (ContinuousLinearMap.snd ℝ _ _).continuous.comp
      (WithLp.prodContinuousLinearEquiv 2 ℝ (PhaseVec n) (PhaseVec n)).continuous
  have h1 : ContinuousAt (fun p : PhasePair n ↦ phaseSnd p i * ψ) (mkPhasePair x z) :=
    ((EuclideanSpace.proj i).continuous.comp hsnd).continuousAt.mul continuousAt_const
  have h2 : ContinuousAt (fun p : PhasePair n ↦ ψ * matrixRowDot A i (phaseFst p))
      (mkPhasePair x z) := by
    have hdot : (fun p : PhasePair n ↦ ψ * matrixRowDot A i (phaseFst p)) =
        fun p ↦ ψ * ⟪matrixRowVec A i, phaseFst p⟫ := by ext p; simp
    rw [hdot]; exact continuousAt_const.mul (continuous_const.inner hfst).continuousAt
  have hsup_cont : ∀ j : Fin r, ContinuousAt (fun p : PhasePair n ↦
      aBar i j * Finset.univ.sup' Finset.univ_nonempty
        fun q : Fin (k j) ↦ f i j q (phaseFst p) * ψ) (mkPhasePair x z) := by
    intro j
    refine continuousAt_const.mul ?_
    have hcont : ∀ s : Finset (Fin (k j)), (hs : s.Nonempty) →
        ContinuousAt (fun p : PhasePair n ↦ s.sup' hs fun q ↦ f i j q (phaseFst p) * ψ)
          (mkPhasePair x z) := by
      intro s hs
      induction hs using Finset.Nonempty.cons_induction with
      | singleton q =>
        have hcomp : ContinuousAt (fun p : PhasePair n ↦ f i j q (phaseFst p)) (mkPhasePair x z) :=
          (hf j q).comp hfst.continuousAt
        have hmul : ContinuousAt (fun p : PhasePair n ↦ f i j q (phaseFst p) * ψ)
            (mkPhasePair x z) := hcomp.mul continuousAt_const
        simpa using hmul
      | cons q t hqt htne ih =>
        have hcomp : ContinuousAt (fun p : PhasePair n ↦ f i j q (phaseFst p)) (mkPhasePair x z) :=
          (hf j q).comp hfst.continuousAt
        simp only [Finset.sup'_cons htne]
        exact (hcomp.mul continuousAt_const).max ih
    exact hcont Finset.univ Finset.univ_nonempty
  have heq : (fun p : PhasePair n ↦ ellGeneral A k aBar f i ψ (phaseFst p) (phaseSnd p)) =
      fun p ↦ phaseSnd p i * ψ - (ψ * matrixRowDot A i (phaseFst p) +
        ∑ j : Fin r, aBar i j * Finset.univ.sup' Finset.univ_nonempty
          fun q : Fin (k j) ↦ f i j q (phaseFst p) * ψ) := by
    ext p; rw [ellGeneral_def, generalSupportCoord_def]
  rw [heq]
  exact h1.sub (h2.add (continuousAt_finset_sum_aux Finset.univ fun j _ ↦ hsup_cont j))

/-- Pointwise superdifferential of $h_i(x, z)$ when $h_i(x, z) > 0$. -/
theorem hasSuperdiffAt_hGeneralCoord_of_pos {n r : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (k : Fin r → ℕ) [∀ j, NeZero (k j)] {aBar : Fin n → Fin r → ℝ}
    {f : (i : Fin n) → (j : Fin r) → Fin (k j) → PhaseVec n → ℝ}
    {i : Fin n} (ha : ∀ j, 0 ≤ aBar i j) {x z : PhaseVec n}
    (hf : ∀ j p, DifferentiableAt ℝ (f i j p) x)
    (hpos : 0 < hGeneralCoord A k aBar f i x z) :
    HasSuperdiffAt
      (fun p : PhasePair n ↦ hGeneralCoord A k aBar f i (phaseFst p) (phaseSnd p))
      (mkPhasePair x z)
      (let ψ := activePsiGeneral A k aBar f i x z
       {ψ • mkPhasePair 0 (phaseBasis i) - ψ • mkPhasePair (matrixRowVec A i) 0} +
        ∑ j : Fin r,
          convexHull ℝ
            ((fun p : Fin (k j) ↦
              mkPhasePair
                ((-aBar i j * ψ) •
                  (InnerProductSpace.toDual ℝ (PhaseVec n)).symm (fderiv ℝ (f i j p) x))
                0) '' activeMaxBranchSet f i j ψ x)) := by
  have hc1 := continuousAt_ellGeneral A k aBar (fun j p ↦ (hf j p).continuousAt) z 1
  have hcm1 := continuousAt_ellGeneral A k aBar (fun j p ↦ (hf j p).continuousAt) z (-1)
  have hsum := ellGeneral_sum_nonpos A k f ha x z
  let ψ := activePsiGeneral A k aBar f i x z
  have hev : (fun p : PhasePair n ↦ ellGeneral A k aBar f i ψ (phaseFst p) (phaseSnd p)) =ᶠ[
      𝓝 (mkPhasePair x z)]
      fun p : PhasePair n ↦ hGeneralCoord A k aBar f i (phaseFst p) (phaseSnd p) := by
    dsimp [ψ]; rw [activePsiGeneral_def]
    by_cases h1 : 0 < ellGeneral A k aBar f i 1 x z
    · rw [ite_eq_left_iff.mpr fun h ↦ (h h1).elim]
      have hm1 : ellGeneral A k aBar f i (-1) x z < ellGeneral A k aBar f i 1 x z := by linarith
      have hev1 := hc1.eventually (Ioi_mem_nhds h1)
      have hev2 := (hc1.sub hcm1).eventually (Ioi_mem_nhds (sub_pos.mpr hm1))
      filter_upwards [hev1, hev2] with p hp1 hp2
      have hlt : ellGeneral A k aBar f i (-1) (phaseFst p) (phaseSnd p) <
          ellGeneral A k aBar f i 1 (phaseFst p) (phaseSnd p) := sub_pos.mp hp2
      have hp1' : 0 < ellGeneral A k aBar f i 1 (phaseFst p) (phaseSnd p) := hp1
      rw [hGeneralCoord_def, max_eq_left hlt.le, max_eq_right hp1'.le]
    · rw [ite_eq_right_iff.mpr fun h ↦ (h1 h).elim]
      have h1_le : ellGeneral A k aBar f i 1 x z ≤ 0 := not_lt.mp h1
      have hm1_pos : 0 < ellGeneral A k aBar f i (-1) x z := by
        rw [hGeneralCoord_def] at hpos
        rcases lt_max_iff.mp hpos with h | h
        · exact (lt_irrefl 0 h).elim
        · exact (lt_max_iff.mp h).resolve_left h1
      have hlt0 : ellGeneral A k aBar f i 1 x z < ellGeneral A k aBar f i (-1) x z := by linarith
      have hev1 := hcm1.eventually (Ioi_mem_nhds hm1_pos)
      have hev2 := (hcm1.sub hc1).eventually (Ioi_mem_nhds (sub_pos.mpr hlt0))
      filter_upwards [hev1, hev2] with p hp1 hp2
      have hlt : ellGeneral A k aBar f i 1 (phaseFst p) (phaseSnd p) <
          ellGeneral A k aBar f i (-1) (phaseFst p) (phaseSnd p) := sub_pos.mp hp2
      have hp1' : 0 < ellGeneral A k aBar f i (-1) (phaseFst p) (phaseSnd p) := hp1
      rw [hGeneralCoord_def, max_eq_right hlt.le, max_eq_right hp1'.le]
  exact hasSuperdiffAt_congr_nhds hev (hasSuperdiffAt_ellGeneral A k ha hf z ψ)

private lemma abs_sup'_sub_sup'_le {ι : Type*} {s : Finset ι} (hs : s.Nonempty) (u v : ι → ℝ) :
    |s.sup' hs u - s.sup' hs v| ≤ s.sup' hs fun q ↦ |u q - v q| := by
  rw [abs_sub_le_iff]
  refine ⟨sub_le_iff_le_add.mpr (Finset.sup'_le _ _ fun q hq ↦ ?_),
    sub_le_iff_le_add.mpr (Finset.sup'_le _ _ fun q hq ↦ ?_)⟩
  · linarith [Finset.le_sup' (f := fun r ↦ |u r - v r|) hq, Finset.le_sup' v hq,
      le_abs_self (u q - v q)]
  · linarith [Finset.le_sup' (f := fun r ↦ |u r - v r|) hq, Finset.le_sup' u hq,
      neg_le_abs (u q - v q)]

private lemma local_lip_hGeneralCoord {n r : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (k : Fin r → ℕ) [∀ j, NeZero (k j)] (aBar : Fin n → Fin r → ℝ)
    {f : (i : Fin n) → (j : Fin r) → Fin (k j) → PhaseVec n → ℝ}
    {i : Fin n} {x : PhaseVec n} (hf : ∀ j p, DifferentiableAt ℝ (f i j p) x)
    (z : PhaseVec n) :
    ∃ K : ℝ, 0 ≤ K ∧ ∃ δ : ℝ, 0 < δ ∧
      ∀ p ∈ Metric.ball (mkPhasePair x z) δ,
        |hGeneralCoord A k aBar f i (phaseFst p) (phaseSnd p) -
          hGeneralCoord A k aBar f i x z| ≤ K * ‖p - mkPhasePair x z‖ := by
  have hbigO : ∀ j (p : Fin (k j)), ∃ C : ℝ, 0 ≤ C ∧
      ∀ᶠ y in 𝓝 x, |f i j p y - f i j p x| ≤ C * ‖y - x‖ := by
    intro j p
    obtain ⟨C, hC⟩ := (hf j p).hasFDerivAt.isBigO_sub.bound
    exact ⟨max C 0, le_max_right C 0, hC.mono fun y hy ↦ by
      rw [Real.norm_eq_abs] at hy
      exact hy.trans (mul_le_mul_of_nonneg_right (le_max_left C 0) (norm_nonneg _))⟩
  choose C hC₀ hC using hbigO
  have hev_all : ∀ᶠ y in 𝓝 x, ∀ j (p : Fin (k j)), |f i j p y - f i j p x| ≤ C j p * ‖y - x‖ := by
    rw [eventually_all]; intro j; rw [eventually_all]; exact hC j
  rcases Metric.eventually_nhds_iff.mp hev_all with ⟨δ, hδ, hball⟩
  let Kf : ℝ := ∑ j : Fin r, |aBar i j| *
    Finset.univ.sup' Finset.univ_nonempty fun p : Fin (k j) ↦ C j p
  let K : ℝ := 1 + ‖matrixRowVec A i‖ + Kf
  have hKf₀ : 0 ≤ Kf := Finset.sum_nonneg fun j _ ↦ mul_nonneg (abs_nonneg _)
    ((hC₀ j 0).trans (Finset.le_sup' (f := fun p ↦ C j p) (Finset.mem_univ 0)))
  refine ⟨K, by positivity, δ, hδ, fun p hp ↦ ?_⟩
  have hfst_le : ‖phaseFst p - x‖ ≤ ‖p - mkPhasePair x z‖ := by
    have hsq := norm_sq_phasePair (p - mkPhasePair x z)
    simp only [phaseFst_sub, phaseFst_mkPhasePair] at hsq
    nlinarith [norm_nonneg (phaseFst p - x), norm_nonneg (p - mkPhasePair x z),
      sq_nonneg ‖phaseSnd p - phaseSnd (mkPhasePair x z)‖]
  have hsnd_le : |phaseSnd p i - z i| ≤ ‖p - mkPhasePair x z‖ := by
    have h1 : |phaseSnd p i - z i| ≤ ‖phaseSnd p - z‖ := by
      have hcoord : (phaseSnd p - z) i = phaseSnd p i - z i := rfl
      rw [← hcoord]
      exact (PiLp.norm_apply_le (phaseSnd p - z) i)
    have hsq := norm_sq_phasePair (p - mkPhasePair x z)
    simp only [phaseSnd_sub, phaseSnd_mkPhasePair] at hsq
    have h2 : ‖phaseSnd p - z‖ ≤ ‖p - mkPhasePair x z‖ := by
      nlinarith [norm_nonneg (phaseSnd p - z), norm_nonneg (p - mkPhasePair x z),
        sq_nonneg ‖phaseFst p - phaseFst (mkPhasePair x z)‖]
    exact h1.trans h2
  have hy_ball : dist (phaseFst p) x < δ := by
    rw [dist_eq_norm]; exact hfst_le.trans_lt (by simpa [dist_eq_norm] using hp)
  have hell_lip : ∀ ψ : ℝ, |ψ| = 1 →
      |ellGeneral A k aBar f i ψ (phaseFst p) (phaseSnd p) - ellGeneral A k aBar f i ψ x z| ≤
        K * ‖p - mkPhasePair x z‖ := by
    intro ψ hψ
    have hsub : ellGeneral A k aBar f i ψ (phaseFst p) (phaseSnd p) -
        ellGeneral A k aBar f i ψ x z =
        (phaseSnd p i - z i) * ψ - ψ * ⟪matrixRowVec A i, phaseFst p - x⟫ -
          ∑ j : Fin r, aBar i j *
            ((Finset.univ.sup' Finset.univ_nonempty fun q : Fin (k j) ↦ f i j q (phaseFst p) * ψ) -
              Finset.univ.sup' Finset.univ_nonempty fun q : Fin (k j) ↦ f i j q x * ψ) := by
      simp only [ellGeneral_def, generalSupportCoord_def, inner_sub_right, inner_matrixRowVec,
        mul_sub, Finset.sum_sub_distrib]; ring
    rw [hsub]
    have ht1 : |(phaseSnd p i - z i) * ψ| ≤ 1 * ‖p - mkPhasePair x z‖ := by
      rw [abs_mul, hψ, mul_one, one_mul]; exact hsnd_le
    have ht2 : |ψ * ⟪matrixRowVec A i, phaseFst p - x⟫| ≤
        ‖matrixRowVec A i‖ * ‖p - mkPhasePair x z‖ := by
      rw [abs_mul, hψ, one_mul, ← Real.norm_eq_abs]
      exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left hfst_le (norm_nonneg _))
    have ht3 : |∑ j : Fin r, aBar i j *
        ((Finset.univ.sup' Finset.univ_nonempty fun q : Fin (k j) ↦ f i j q (phaseFst p) * ψ) -
          Finset.univ.sup' Finset.univ_nonempty fun q : Fin (k j) ↦ f i j q x * ψ)| ≤
        Kf * ‖p - mkPhasePair x z‖ := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun j _ ↦ ?_
      rw [abs_mul, mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      refine (abs_sup'_sub_sup'_le Finset.univ_nonempty _ _).trans ?_
      rw [Finset.sup'_le_iff]
      intro q _
      have hmul : |f i j q (phaseFst p) * ψ - f i j q x * ψ| =
          |f i j q (phaseFst p) - f i j q x| := by rw [← sub_mul, abs_mul, hψ, mul_one]
      rw [hmul]
      have hsup_nonneg : 0 ≤ Finset.univ.sup' Finset.univ_nonempty fun r : Fin (k j) ↦ C j r :=
        (hC₀ j q).trans (Finset.le_sup' (f := fun r ↦ C j r) (Finset.mem_univ q))
      exact (hball hy_ball j q).trans
        (mul_le_mul (Finset.le_sup' (f := fun r ↦ C j r) (Finset.mem_univ q))
          hfst_le (norm_nonneg _) hsup_nonneg)
    have htri : ∀ a b c : ℝ, |a - b - c| ≤ |a| + |b| + |c| := fun a b c ↦ by
      calc |a - b - c| ≤ |a - b| + |c| := abs_sub (a - b) c
        _ ≤ |a| + |b| + |c| := by linarith [abs_sub a b]
    exact (htri _ _ _).trans (by dsimp [K]; linarith)
  have hmax_lip : ∀ a₁ b₁ a₂ b₂ : ℝ, |max a₁ b₁ - max a₂ b₂| ≤ max |a₁ - a₂| |b₁ - b₂| := by
    intro a₁ b₁ a₂ b₂
    rw [abs_sub_le_iff]
    refine ⟨sub_le_iff_le_add.mpr (max_le ?_ ?_), sub_le_iff_le_add.mpr (max_le ?_ ?_)⟩
    · linarith [le_max_left a₂ b₂, le_abs_self (a₁ - a₂), le_max_left |a₁ - a₂| |b₁ - b₂|]
    · linarith [le_max_right a₂ b₂, le_abs_self (b₁ - b₂), le_max_right |a₁ - a₂| |b₁ - b₂|]
    · linarith [le_max_left a₁ b₁, neg_le_abs (a₁ - a₂), le_max_left |a₁ - a₂| |b₁ - b₂|]
    · linarith [le_max_right a₁ b₁, neg_le_abs (b₁ - b₂), le_max_right |a₁ - a₂| |b₁ - b₂|]
  rw [hGeneralCoord_def, hGeneralCoord_def]
  refine (hmax_lip _ _ _ _).trans (max_le ?_ ((hmax_lip _ _ _ _).trans (max_le ?_ ?_)))
  · rw [sub_self, abs_zero]; exact mul_nonneg (by positivity) (norm_nonneg _)
  · exact hell_lip 1 (by norm_num)
  · exact hell_lip (-1) (by norm_num)

/-- Pointwise superdifferential of $\frac{1}{2} h_i^2(x, z)$ on `PhasePair n`. -/
theorem hasSuperdiffAt_half_hGeneralCoord_sq {n r : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (k : Fin r → ℕ) [∀ j, NeZero (k j)] {aBar : Fin n → Fin r → ℝ}
    {f : (i : Fin n) → (j : Fin r) → Fin (k j) → PhaseVec n → ℝ}
    {i : Fin n} (ha : ∀ j, 0 ≤ aBar i j) {x z : PhaseVec n}
    (hf : ∀ j p, DifferentiableAt ℝ (f i j p) x) :
    HasSuperdiffAt
      (fun p : PhasePair n ↦ 2⁻¹ * hGeneralCoord A k aBar f i (phaseFst p) (phaseSnd p) ^ 2)
      (mkPhasePair x z)
      (halfHGeneralCoordSuperdiff A k aBar f i x z) := by
  dsimp [halfHGeneralCoordSuperdiff]
  split_ifs with hpos
  · exact (hasSuperdiffAt_hGeneralCoord_of_pos A k ha hf hpos).half_sq_of_pos
      (by simpa using hpos)
  · have hx0 : hGeneralCoord A k aBar f i x z = 0 :=
      le_antisymm (not_lt.mp hpos) (by rw [hGeneralCoord_def]; exact le_max_left 0 _)
    obtain ⟨K, hK₀, δ, hδ, hlip⟩ := local_lip_hGeneralCoord A k aBar hf z
    refine hasSuperdiffAt_half_sq_of_eq_zero (by simpa using hx0) ⟨K, hK₀, δ, hδ, fun p hp ↦ ?_⟩
    simpa [hx0] using hlip p hp

/-- Explicit right-hand directional derivative of $\frac{1}{2} h_i^2(x, z)$ on `PhasePair n`. -/
theorem rightDirDeriv_half_hGeneralCoord_sq {n r : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (k : Fin r → ℕ) [∀ j, NeZero (k j)] {aBar : Fin n → Fin r → ℝ}
    {f : (i : Fin n) → (j : Fin r) → Fin (k j) → PhaseVec n → ℝ}
    {i : Fin n} (ha : ∀ j, 0 ≤ aBar i j) {x z : PhaseVec n}
    (hf : ∀ j p, DifferentiableAt ℝ (f i j p) x) (g : PhasePair n) :
    rightDirDeriv
      (fun p : PhasePair n ↦ 2⁻¹ * hGeneralCoord A k aBar f i (phaseFst p) (phaseSnd p) ^ 2)
      (mkPhasePair x z) g =
      let ψ := activePsiGeneral A k aBar f i x z
      hGeneralCoord A k aBar f i x z *
        (ψ * phaseSnd g i - ⟪ψ • matrixRowVec A i, phaseFst g⟫ +
          ∑ j : Fin r,
            sInf ((fun p : Fin (k j) ↦
              ⟪(-aBar i j * ψ) •
                (InnerProductSpace.toDual ℝ (PhaseVec n)).symm (fderiv ℝ (f i j p) x),
                phaseFst g⟫) '' activeMaxBranchSet f i j ψ x)) := by
  let ψ := activePsiGeneral A k aBar f i x z
  by_cases hpos : 0 < hGeneralCoord A k aBar f i x z
  · have hlin_fn : (fun p : PhasePair n ↦
        phaseSnd p i * ψ - ψ * matrixRowDot A i (phaseFst p)) =
        fun p ↦ ⟪ψ • mkPhasePair 0 (phaseBasis i) - ψ • mkPhasePair (matrixRowVec A i) 0, p⟫ := by
      ext p
      rw [inner_sub_left, real_inner_smul_left, real_inner_smul_left, inner_phasePair,
        inner_phasePair]
      simp; ring
    have hd_lin : HasRightDirDerivAt
        (fun p : PhasePair n ↦ phaseSnd p i * ψ - ψ * matrixRowDot A i (phaseFst p))
        (mkPhasePair x z) g (ψ * phaseSnd g i - ⟪ψ • matrixRowVec A i, phaseFst g⟫) := by
      have hsup := hasSuperdiffAt_of_hasFDerivAt
        (h := fun p : PhasePair n ↦
          ⟪ψ • mkPhasePair 0 (phaseBasis i) - ψ • mkPhasePair (matrixRowVec A i) 0, p⟫)
        (x := mkPhasePair x z) ((InnerProductSpace.toDual ℝ (PhasePair n) _).hasFDerivAt)
      rw [hasSuperdiffAt_def] at hsup
      obtain ⟨v, hd, ⟨⟨_, rfl, rfl⟩, _⟩⟩ := hsup.2.2.2 g
      rw [← hlin_fn] at hd
      have hv_eq : ψ * phaseSnd g i - ⟪ψ • matrixRowVec A i, phaseFst g⟫ =
          ⟪(InnerProductSpace.toDual ℝ (PhasePair n)).symm
            ((InnerProductSpace.toDual ℝ (PhasePair n))
              (ψ • mkPhasePair 0 (phaseBasis i) - ψ • mkPhasePair (matrixRowVec A i) 0)), g⟫ := by
        rw [LinearIsometryEquiv.symm_apply_apply, inner_sub_left, real_inner_smul_left,
          real_inner_smul_left, inner_phasePair, inner_phasePair]
        simp [real_inner_smul_left]
      exact hv_eq ▸ hd
    have hd_j : ∀ j : Fin r, HasRightDirDerivAt
        (fun p : PhasePair n ↦ -aBar i j * Finset.univ.sup' Finset.univ_nonempty
          fun q : Fin (k j) ↦ f i j q (phaseFst p) * ψ)
        (mkPhasePair x z) g
        (sInf ((fun p : Fin (k j) ↦
          ⟪(-aBar i j * ψ) •
            (InnerProductSpace.toDual ℝ (PhaseVec n)).symm (fderiv ℝ (f i j p) x),
            phaseFst g⟫) '' activeMaxBranchSet f i j ψ x)) := by
      intro j
      have hs := hasSuperdiffAt_neg_scaled_max (ha j) (fun q ↦ (hf j q).hasFDerivAt) ψ (z := z)
      rw [hasSuperdiffAt_def] at hs
      obtain ⟨v, hd, hleast⟩ := hs.2.2.2 g
      suffices hv : v = sInf ((fun p : Fin (k j) ↦
          ⟪(-aBar i j * ψ) •
            (InnerProductSpace.toDual ℝ (PhaseVec n)).symm (fderiv ℝ (f i j p) x),
            phaseFst g⟫) '' activeMaxBranchSet f i j ψ x) by exact hv ▸ hd
      let S_num := (fun p : Fin (k j) ↦
        ⟪(-aBar i j * ψ) •
          (InnerProductSpace.toDual ℝ (PhaseVec n)).symm (fderiv ℝ (f i j p) x),
          phaseFst g⟫) '' activeMaxBranchSet f i j ψ x
      obtain ⟨m, hm_mem, hm_lb⟩ : ∃ m, IsLeast S_num m := by
        obtain ⟨y, hy_mem, hy_le⟩ :=
          S_num.exists_min_image id (Set.toFinite S_num)
            ((activeMaxBranchSet_nonempty f i j ψ x).image _)
        exact ⟨y, hy_mem, fun z hz ↦ hy_le z hz⟩
      rw [IsLeast.csInf_eq ⟨hm_mem, hm_lb⟩]
      refine hleast.unique ⟨?_, ?_⟩
      · rcases hm_mem with ⟨p, hp, rfl⟩
        refine ⟨mkPhasePair ((-aBar i j * ψ) •
          (InnerProductSpace.toDual ℝ (PhaseVec n)).symm (fderiv ℝ (f i j p) x)) 0,
          subset_convexHull ℝ _ ⟨p, hp, rfl⟩, ?_⟩
        dsimp only
        rw [inner_phasePair]; simp
      · rintro _ ⟨u, hu, rfl⟩
        have hH : Convex ℝ {u : PhasePair n | m ≤ ⟪u, g⟫} := by
          intro u₁ hu₁ u₂ hu₂ c₁ c₂ hc₁ hc₂ hsum
          change m ≤ ⟪c₁ • u₁ + c₂ • u₂, g⟫
          rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]
          have h1 := mul_le_mul_of_nonneg_left hu₁ hc₁
          have h2 := mul_le_mul_of_nonneg_left hu₂ hc₂
          have hm : m = c₁ * m + c₂ * m := by linear_combination -m * hsum
          linarith
        refine convexHull_min ?_ hH hu
        rintro _ ⟨p, hp, rfl⟩
        change m ≤ ⟪mkPhasePair _ 0, g⟫
        rw [inner_phasePair]; simp only [phaseFst_mkPhasePair, phaseSnd_mkPhasePair,
          inner_zero_left, add_zero]
        exact hm_lb ⟨p, hp, rfl⟩
    have hd_sum : HasRightDirDerivAt
        (fun p : PhasePair n ↦ ∑ j : Fin r, -aBar i j * Finset.univ.sup' Finset.univ_nonempty
          fun q : Fin (k j) ↦ f i j q (phaseFst p) * ψ)
        (mkPhasePair x z) g
        (∑ j : Fin r, sInf ((fun p : Fin (k j) ↦
          ⟪(-aBar i j * ψ) •
            (InnerProductSpace.toDual ℝ (PhaseVec n)).symm (fderiv ℝ (f i j p) x),
            phaseFst g⟫) '' activeMaxBranchSet f i j ψ x)) := by
      classical
      have : ∀ s : Finset (Fin r), HasRightDirDerivAt
          (fun p : PhasePair n ↦ ∑ j ∈ s, -aBar i j * Finset.univ.sup' Finset.univ_nonempty
            fun q : Fin (k j) ↦ f i j q (phaseFst p) * ψ) (mkPhasePair x z) g
          (∑ j ∈ s, sInf ((fun p : Fin (k j) ↦
            ⟪(-aBar i j * ψ) •
              (InnerProductSpace.toDual ℝ (PhaseVec n)).symm (fderiv ℝ (f i j p) x),
              phaseFst g⟫) '' activeMaxBranchSet f i j ψ x)) := by
        intro s; induction s using Finset.induction_on with
        | empty => simpa using HasRightDirDerivAt.const 0 (mkPhasePair x z) g
        | @insert j s hjs ih => simp only [Finset.sum_insert hjs]; exact (hd_j j).add ih
      exact this Finset.univ
    have hd_ell : HasRightDirDerivAt
        (fun p : PhasePair n ↦ ellGeneral A k aBar f i ψ (phaseFst p) (phaseSnd p))
        (mkPhasePair x z) g
        (ψ * phaseSnd g i - ⟪ψ • matrixRowVec A i, phaseFst g⟫ +
          ∑ j : Fin r, sInf ((fun p : Fin (k j) ↦
            ⟪(-aBar i j * ψ) •
              (InnerProductSpace.toDual ℝ (PhaseVec n)).symm (fderiv ℝ (f i j p) x),
              phaseFst g⟫) '' activeMaxBranchSet f i j ψ x)) := by
      have heq : (fun p : PhasePair n ↦ ellGeneral A k aBar f i ψ (phaseFst p) (phaseSnd p)) =
          fun p ↦ (phaseSnd p i * ψ - ψ * matrixRowDot A i (phaseFst p)) +
            ∑ j : Fin r, -aBar i j * Finset.univ.sup' Finset.univ_nonempty
              fun q : Fin (k j) ↦ f i j q (phaseFst p) * ψ := by
        ext p; simp only [ellGeneral_def, generalSupportCoord_def, neg_mul,
          Finset.sum_neg_distrib]; ring
      rw [heq]; exact hd_lin.add hd_sum
    have hsup_ell := hasSuperdiffAt_ellGeneral A k ha hf z ψ
    have hsup_h := hasSuperdiffAt_hGeneralCoord_of_pos A k ha hf hpos
    have hsup_sq := hsup_h.half_sq_of_pos (by simpa using hpos)
    rw [hasSuperdiffAt_def] at hsup_ell hsup_h hsup_sq
    obtain ⟨v_ell, hd_ell', hl_ell⟩ := hsup_ell.2.2.2 g
    obtain ⟨v_h, hd_h, hl_h⟩ := hsup_h.2.2.2 g
    obtain ⟨v_sq, hd_sq, hl_sq⟩ := hsup_sq.2.2.2 g
    have hv_sq : v_sq = hGeneralCoord A k aBar f i x z * v_h := by
      rcases hl_h with ⟨⟨w, hw, rfl⟩, hlb⟩
      refine hl_sq.unique ⟨⟨hGeneralCoord A k aBar f i x z • w, smul_mem_smul_set hw, ?_⟩, ?_⟩
      · simp [real_inner_smul_left]; ring
      · rintro _ ⟨_, ⟨u, hu, rfl⟩, rfl⟩
        change _ * ⟪w, g⟫ ≤ ⟪_ • u, g⟫
        rw [real_inner_smul_left]
        exact mul_le_mul_of_nonneg_left (hlb ⟨u, hu, rfl⟩) hpos.le
    rw [hv_sq, hl_h.unique hl_ell, hd_ell'.unique hd_ell] at hd_sq
    exact hd_sq.rightDirDeriv_eq
  · have hx0 : hGeneralCoord A k aBar f i x z = 0 :=
      le_antisymm (not_lt.mp hpos) (by rw [hGeneralCoord_def]; exact le_max_left 0 _)
    have hs := hasSuperdiffAt_half_hGeneralCoord_sq A k ha (z := z) hf
    simp only [halfHGeneralCoordSuperdiff, hpos, ↓reduceIte] at hs
    rw [hasSuperdiffAt_def] at hs
    obtain ⟨v, hd, ⟨⟨_, rfl, rfl⟩, _⟩⟩ := hs.2.2.2 g
    simp only [inner_zero_left] at hd
    rw [hd.rightDirDeriv_eq, hx0, zero_mul]

/-- Pointwise superdifferential of $\frac{1}{2} \|h(x, z)\|^2$ in the general Section 6
setting. -/
theorem hasSuperdiffAt_half_hGeneralVec_sq {n r : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (k : Fin r → ℕ) [∀ j, NeZero (k j)] {aBar : Fin n → Fin r → ℝ}
    {f : (i : Fin n) → (j : Fin r) → Fin (k j) → PhaseVec n → ℝ}
    (ha : ∀ i j, 0 ≤ aBar i j) {x z : PhaseVec n}
    (hf : ∀ i j p, DifferentiableAt ℝ (f i j p) x) :
    HasSuperdiffAt
      (fun p : PhasePair n ↦ 2⁻¹ * ‖hGeneralVec A k aBar f (phaseFst p) (phaseSnd p)‖ ^ 2)
      (mkPhasePair x z)
      (halfHGeneralVecSuperdiff A k aBar f x z) := by
  have heq : (fun p : PhasePair n ↦
      2⁻¹ * ‖hGeneralVec A k aBar f (phaseFst p) (phaseSnd p)‖ ^ 2) =
      fun p : PhasePair n ↦
        ∑ i : Fin n, 2⁻¹ * hGeneralCoord A k aBar f i (phaseFst p) (phaseSnd p) ^ 2 := by
    ext p; simp [EuclideanSpace.norm_sq_eq, Finset.mul_sum]
  rw [heq, halfHGeneralVecSuperdiff]
  exact hasSuperdiffAt_sum Finset.univ fun i _ ↦
    hasSuperdiffAt_half_hGeneralCoord_sq A k (ha i) (hf i)

/-- Pointwise superdifferential of $\frac{1}{2} h_i^2(x, z)$ in the special Section 3–5
setting. -/
theorem hasSuperdiffAt_half_hSpecialCoord_sq {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    {aBar : Fin n → ℝ} {i : Fin n} (ha : 0 ≤ aBar i) (x z : PhaseVec n) :
    HasSuperdiffAt
      (fun p : PhasePair n ↦ 2⁻¹ * hSpecialCoord A aBar i (phaseFst p) (phaseSnd p) ^ 2)
      (mkPhasePair x z)
      (halfHSpecialCoordSuperdiff A aBar i x z) := by
  have hdiff : ∀ (j : Fin n) (p : Fin 2), DifferentiableAt ℝ (specialBranchFun n j p) x :=
    fun j p ↦ (hasFDerivAt_specialBranchFun j p x).differentiableAt
  simpa using hasSuperdiffAt_half_hGeneralCoord_sq A (fun _ : Fin n ↦ 2)
    (aBar := fun i _ ↦ aBar i) (f := fun _ ↦ specialBranchFun n) (i := i)
    (fun _ ↦ ha) (z := z) hdiff

/-- Pointwise superdifferential of $\frac{1}{2} \|h(x, z)\|^2$ in the special Section 3–5
setting. -/
theorem hasSuperdiffAt_half_hSpecialVec_sq {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    {aBar : Fin n → ℝ} (ha : ∀ i, 0 ≤ aBar i) (x z : PhaseVec n) :
    HasSuperdiffAt
      (fun p : PhasePair n ↦ 2⁻¹ * ‖hSpecialVec A aBar (phaseFst p) (phaseSnd p)‖ ^ 2)
      (mkPhasePair x z)
      (halfHSpecialVecSuperdiff A aBar x z) := by
  have hdiff : ∀ (j : Fin n) (p : Fin 2), DifferentiableAt ℝ (specialBranchFun n j p) x :=
    fun j p ↦ (hasFDerivAt_specialBranchFun j p x).differentiableAt
  simpa using hasSuperdiffAt_half_hGeneralVec_sq A (fun _ : Fin n ↦ 2)
    (aBar := fun i _ ↦ aBar i) (f := fun _ ↦ specialBranchFun n)
    (fun i _ ↦ ha i) (z := z) (fun _ j p ↦ hdiff j p)

end Papers.arxiv_2305_01781
