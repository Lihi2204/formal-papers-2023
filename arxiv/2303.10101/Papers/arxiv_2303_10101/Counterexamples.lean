module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jan Rolfes, Robert Schüler, Marc Christian
   Zimmermann, "Bounds on polarization problems on compact sets via mixed integer programming",
   arXiv:2303.10101, https://arxiv.org/abs/2303.10101. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2303_10101.DarkestPoints
public import Papers.arxiv_2303_10101.Hierarchy
import Mathlib.Analysis.Calculus.MeanValue
import TauCeti.Analysis.Convex.Caratheodory

/-!
# Counterexamples to Pointwise-Control Convergence and Joint Non-Vacuity

Counterexamples to the literal pointwise-control convergence statements in Section 3.2 of
Jan Rolfes, Robert Schüler, and Marc Christian Zimmermann, *Bounds on polarization problems on
compact sets via mixed integer programming* (arXiv:2303.10101), together with a joint non-vacuity
witness on the two-dimensional closed unit disk:

- **`counterexample_lower_convergence`**: constructs $A = [0, 1] \subset \mathbb{R}$, Gaussian
  kernel $f(t) = e^{-t^2}$, pointwise control family $g_{c, p}(\varepsilon) = \varepsilon +
  2 \mathbf{1}_{p \neq 0} \min(1, \varepsilon / \|p\|)$, $\Lambda = \{0\}$, and $\varepsilon_k$-nets
  $\Gamma_k \subseteq A$ with $\varepsilon_k \to 0^+$ whose optimal lower-bound MIP values $x_k$
  have a cluster point $\bar{x} \le -1 < e^{-1} \le \mathrm{val}(\text{lower\_inter})$.
- **`counterexample_upper_convergence`**: constructs $g_{c, p}(\varepsilon) = \varepsilon +
  2 \mathbf{1}_{c \neq 0} \min(1, \varepsilon / \|c\|)$, $1$-net $\Gamma = \{0, 1\}$ of $A =
  [0, 1]$, and $\varepsilon_k$-nets $\Lambda_k \subseteq A$ whose optimal upper-bound MIP solutions
  $(x_k, \omega_k)$ have a cluster point $(\bar{x}, \bar{\omega})$ with
  $\mathrm{val}(\text{upper\_inter}) \le 1 < 2 \le \bar{x}$ that is infeasible for the intermediate
  upper-bound program.
- **`nonvacuity_main_theorems`**: jointly instantiates the main optimality, darkest-point
  location, bounding hierarchy, and binary reduction theorems on the 2D closed unit disk with
  $N = 3$ and $f(t) = e^{-5 t^2}$.

All proofs use standard Lean axioms only.

## Main declarations

- `counterexample_lower_convergence`
- `counterexample_upper_convergence`
- `nonvacuity_main_theorems`

## Source correspondence

- Section 3.2 (`sn-article.tex`, lines 556–611):
  counterexamples to literal `thm:lower_convergence` and `thm:upper_convergence` under the
  pointwise control-function definition (lines 363–372); joint non-vacuity for Sections 2–3.1.

## Formalization Notes

- Both `counterexample_lower_convergence` and `counterexample_upper_convergence` witness that
  pointwise continuity of $\varepsilon \mapsto g_{c, p}(\varepsilon)$ alone does not imply
  continuity at $0$ of the pointwise supremum over $p \in A$ or $c \in \mathrm{conv}(A)$.
-/

public section

namespace Papers.arxiv_2303_10101

open Set Metric Filter Topology

section Helpers

private abbrev unitInterval1D : Set (EuclideanSpace ℝ (Fin 1)) := {x | 0 ≤ x 0 ∧ x 0 ≤ 1}

private noncomputable def e0 : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1

private theorem norm_fin1 (x : EuclideanSpace ℝ (Fin 1)) : ‖x‖ = |x 0| := by
  rw [EuclideanSpace.norm_eq]; simp [Real.sqrt_sq_eq_abs]

private theorem dist_fin1 (x y : EuclideanSpace ℝ (Fin 1)) : dist x y = |x 0 - y 0| := by
  rw [dist_eq_norm, norm_fin1]; rfl

private theorem e0_apply : e0 0 = 1 := by simp [e0]

private theorem zero_mem_unitInterval1D : (0 : EuclideanSpace ℝ (Fin 1)) ∈ unitInterval1D := by
  simp [unitInterval1D]

private theorem e0_mem_unitInterval1D : e0 ∈ unitInterval1D := by
  simp [unitInterval1D, e0_apply]

private theorem convexHull_unitInterval1D : convexHull ℝ unitInterval1D = unitInterval1D := by
  refine Convex.convexHull_eq fun x hx y hy a b ha hb hab ↦ ⟨?_, ?_⟩
  · change 0 ≤ a * x 0 + b * y 0; exact add_nonneg (mul_nonneg ha hx.1) (mul_nonneg hb hy.1)
  · change a * x 0 + b * y 0 ≤ 1; nlinarith [hx.2, hy.2]

private theorem isCompact_unitInterval1D : IsCompact unitInterval1D := by
  have hcont : Continuous (fun x : EuclideanSpace ℝ (Fin 1) ↦ x 0) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).continuous
  have hclosed : IsClosed unitInterval1D :=
    (isClosed_le continuous_const hcont).inter (isClosed_le hcont continuous_const)
  refine (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1).of_isClosed_subset hclosed ?_
  intro x hx; rw [mem_closedBall, dist_zero_right, norm_fin1, abs_of_nonneg hx.1]; exact hx.2

private theorem gaussian_one_lipschitz :
    ∀ s ≥ 0, ∀ t ≥ 0, |Real.exp (-s ^ 2) - Real.exp (-t ^ 2)| ≤ |s - t| := by
  have hderiv : ∀ x ∈ Ici (0 : ℝ),
      HasDerivWithinAt (fun u : ℝ ↦ Real.exp (-u ^ 2))
        (Real.exp (-x ^ 2) * (-(2 * x))) (Ici 0) x := fun x _ ↦ by
    have hmul : HasDerivAt (fun u : ℝ ↦ -(u * u)) (-(1 * x + x * 1)) x :=
      ((hasDerivAt_id x).mul (hasDerivAt_id x)).neg
    rw [show (fun u : ℝ ↦ -(u * u)) = fun u : ℝ ↦ -u ^ 2 by ext u; ring,
      show -(1 * x + x * 1) = -(2 * x) by ring] at hmul
    exact ((Real.hasDerivAt_exp _).comp x hmul).hasDerivWithinAt
  have hbound : ∀ x ∈ Ici (0 : ℝ), ‖Real.exp (-x ^ 2) * (-(2 * x))‖ ≤ 1 := fun x hx ↦ by
    have hx0 : 0 ≤ x := mem_Ici.mp hx
    rw [Real.norm_eq_abs, abs_mul, abs_neg, abs_of_pos (Real.exp_pos _),
      abs_of_nonneg (by linarith)]
    have h1 : 2 * x ≤ Real.exp (x ^ 2) :=
      (by nlinarith [sq_nonneg (x - 1)] : 2 * x ≤ x ^ 2 + 1).trans (Real.add_one_le_exp (x ^ 2))
    calc Real.exp (-x ^ 2) * (2 * x)
        ≤ Real.exp (-x ^ 2) * Real.exp (x ^ 2) := mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
      _ = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  intro s hs t ht
  simpa [Real.norm_eq_abs] using
    (convex_Ici (0 : ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le hderiv hbound ht hs

private theorem isRadialKernel_gaussian_one :
    IsRadialKernel (fun t : ℝ ↦ Real.exp (-t ^ 2)) := by
  have h := isRadialKernel_gaussian (a := 1) zero_lt_one
  rwa [show (fun t : ℝ ↦ Real.exp (-1 * t ^ 2)) = fun t : ℝ ↦ Real.exp (-t ^ 2) by
    ext t; ring_nf] at h

private noncomputable def bumpTerm (z : EuclideanSpace ℝ (Fin 1)) (ε : ℝ) : ℝ :=
  if z = 0 then 0 else 2 * min 1 (ε / ‖z‖)

private theorem bumpTerm_zero (z : EuclideanSpace ℝ (Fin 1)) : bumpTerm z 0 = 0 := by
  by_cases hz : z = 0 <;> simp [bumpTerm, hz]

private theorem continuousOn_bumpTerm (z : EuclideanSpace ℝ (Fin 1)) :
    ContinuousOn (bumpTerm z) (Ici 0) := by
  by_cases hz : z = 0
  · rw [show bumpTerm z = fun _ ↦ (0 : ℝ) from funext fun _ ↦ by simp [bumpTerm, hz]]
    exact continuousOn_const
  · rw [show bumpTerm z = fun ε : ℝ ↦ 2 * min 1 (ε / ‖z‖) from
      funext fun _ ↦ by simp [bumpTerm, hz]]
    exact (continuous_const.mul (continuous_const.min (continuous_id.div_const ‖z‖))).continuousOn

private theorem monotoneOn_bumpTerm (z : EuclideanSpace ℝ (Fin 1)) :
    MonotoneOn (bumpTerm z) (Ici 0) := by
  by_cases hz : z = 0
  · rw [show bumpTerm z = fun _ ↦ (0 : ℝ) from funext fun _ ↦ by simp [bumpTerm, hz]]
    exact monotoneOn_const
  · rw [show bumpTerm z = fun ε : ℝ ↦ 2 * min 1 (ε / ‖z‖) from
      funext fun _ ↦ by simp [bumpTerm, hz]]
    intro s _ t _ hst
    exact mul_le_mul_of_nonneg_left
      (min_le_min_left 1 (div_le_div_of_nonneg_right hst (norm_nonneg z))) (by norm_num)

private theorem bumpTerm_nonneg (z : EuclideanSpace ℝ (Fin 1)) {ε : ℝ} (hε : 0 ≤ ε) :
    0 ≤ bumpTerm z ε := by
  rw [← bumpTerm_zero z]
  exact monotoneOn_bumpTerm z (mem_Ici.mpr le_rfl) (mem_Ici.mpr hε) hε

private theorem bumpTerm_le_two (z : EuclideanSpace ℝ (Fin 1)) (ε : ℝ) :
    bumpTerm z ε ≤ 2 := by
  by_cases hz : z = 0
  · simp [bumpTerm, hz]
  · simp only [bumpTerm, hz, ↓reduceIte]; linarith [min_le_left (1 : ℝ) (ε / ‖z‖)]

private theorem bumpTerm_half_smul {ε : ℝ} (hε : 0 < ε) :
    bumpTerm ((ε / 2) • e0) ε = 2 := by
  have hne : (ε / 2) • e0 ≠ 0 := fun h0 ↦ by
    have hval := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) h0
    simp [e0_apply] at hval; linarith
  have hnorm : ‖(ε / 2) • e0‖ = ε / 2 := by
    rw [norm_smul, norm_fin1, e0_apply, abs_one, mul_one, Real.norm_of_nonneg (by linarith)]
  simp only [bumpTerm, hne, ↓reduceIte, hnorm]
  rw [show ε / (ε / 2) = 2 by field_simp, min_eq_left (by norm_num : (1 : ℝ) ≤ 2)]
  norm_num

private theorem isControlFamily_gaussian_add
    {h : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → ℝ → ℝ}
    (hzero : ∀ c p, h c p 0 = 0) (hcont : ∀ c p, ContinuousOn (h c p) (Ici 0))
    (hmono : ∀ c p, MonotoneOn (h c p) (Ici 0)) (hnn : ∀ c p ε, 0 ≤ ε → 0 ≤ h c p ε) :
    IsControlFamily (fun t : ℝ ↦ Real.exp (-t ^ 2)) unitInterval1D
      (fun c p ε ↦ ε + h c p ε) := by
  rw [isControlFamily_iff]
  intro c _ p _
  refine ⟨by simp [hzero], continuousOn_id.add (hcont c p),
    fun s hs t ht hst ↦ add_le_add hst (hmono c p hs ht hst), fun c' _ ↦ ?_, fun p' _ ↦ ?_⟩
  · have hlip := gaussian_one_lipschitz (dist c p) dist_nonneg (dist c' p) dist_nonneg
    linarith [abs_dist_sub_le c c' p, hnn c p (dist c c') dist_nonneg]
  · have hlip := gaussian_one_lipschitz (dist c p) dist_nonneg (dist c p') dist_nonneg
    have htri : |dist c p - dist c p'| ≤ dist p p' := by
      rw [dist_comm c p, dist_comm c p']; exact abs_dist_sub_le p p' c
    linarith [hnn c p (dist p p') dist_nonneg]

private noncomputable def epsSeq (k : ℕ) : ℝ := 1 / ((k : ℝ) + 2)

private theorem epsSeq_pos (k : ℕ) : 0 < epsSeq k := by dsimp [epsSeq]; positivity

private theorem epsSeq_le_half (k : ℕ) : epsSeq k ≤ 1 / 2 := by
  dsimp [epsSeq]
  rw [div_le_div_iff₀ (by positivity) (by norm_num)]
  linarith [Nat.cast_nonneg (α := ℝ) k]

private theorem tendsto_epsSeq : Tendsto epsSeq atTop (𝓝 0) :=
  ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)).congr
    fun k ↦ by dsimp [epsSeq]; push_cast; ring

private theorem half_epsSeq_mem_unitInterval1D (k : ℕ) :
    (epsSeq k / 2) • e0 ∈ unitInterval1D := by
  have hpos := epsSeq_pos k; have hle := epsSeq_le_half k
  refine ⟨?_, ?_⟩
  · change 0 ≤ (epsSeq k / 2) * e0 0; rw [e0_apply, mul_one]; linarith
  · change (epsSeq k / 2) * e0 0 ≤ 1; rw [e0_apply, mul_one]; linarith

private theorem isEpsNet_insert {S : Set (EuclideanSpace ℝ (Fin 1))} {ε : ℝ}
    {N : Finset (EuclideanSpace ℝ (Fin 1))} {q : EuclideanSpace ℝ (Fin 1)}
    (hq : q ∈ S) (hN : IsEpsNet S ε N) :
    IsEpsNet S ε (insert q N) := by
  classical
  refine ⟨fun x hx ↦ ?_, fun p hp ↦ ?_⟩
  · rw [Finset.mem_coe, Finset.mem_insert] at hx
    rcases hx with rfl | hxN
    · exact hq
    · exact hN.1 hxN
  · obtain ⟨c, hcN, hpc⟩ := hN.2 p hp
    exact ⟨c, Finset.mem_insert_of_mem hcN, hpc⟩

end Helpers

/-- Counterexample to the literal lower-bound convergence claim under the pointwise definition of
control function families: there exist a compact nonempty set $A \subset \mathbb{R}$, radial kernel
$f$, valid pointwise control family $g$, finite sample $\Lambda \subseteq \mathrm{conv}(A)$, and
$\varepsilon_k$-nets $\Gamma_k \subseteq A$ with $\varepsilon_k \to 0^+$ such that optimal
solutions $(x_k, y_k)$ of the lower-bound MIP admit a cluster point $(\bar{x}, \bar{y})$ strictly
below the intermediate lower-bound optimum. -/
theorem counterexample_lower_convergence :
    ∃ (A : Set (EuclideanSpace ℝ (Fin 1)))
      (f : ℝ → ℝ)
      (g : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → ℝ → ℝ)
      (Λ : Finset (EuclideanSpace ℝ (Fin 1)))
      (ε : ℕ → ℝ)
      (Γ : ℕ → Finset (EuclideanSpace ℝ (Fin 1)))
      (x : ℕ → ℝ)
      (y : ℕ → (Λ → ℕ))
      (xbar : ℝ)
      (ybar : Λ → ℕ),
      A.Nonempty ∧
      IsCompact A ∧
      IsRadialKernel f ∧
      IsControlFamily f A g ∧
      (Λ : Set (EuclideanSpace ℝ (Fin 1))) ⊆ convexHull ℝ A ∧
      Λ.Nonempty ∧
      (∀ k, 0 < ε k) ∧
      Tendsto ε atTop (𝓝 0) ∧
      (∀ k, IsEpsNet A (ε k) (Γ k)) ∧
      (∀ k, (x k, y k) ∈ mipLowerFeasible f g Λ (Γ k) (ε k) 1 ∧
        x k = mipLowerVal f g Λ (Γ k) (ε k) 1) ∧
      MapClusterPt (xbar, ybar) atTop (fun k ↦ (x k, y k)) ∧
      xbar < mipLowerInterVal f A Λ 1 := by
  classical
  let A : Set (EuclideanSpace ℝ (Fin 1)) := unitInterval1D
  let f : ℝ → ℝ := fun t ↦ Real.exp (-t ^ 2)
  let g : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → ℝ → ℝ :=
    fun _ p ε ↦ ε + bumpTerm p ε
  let Λ : Finset (EuclideanSpace ℝ (Fin 1)) := {0}
  have hAne : A.Nonempty := ⟨0, zero_mem_unitInterval1D⟩
  have hAcpt : IsCompact A := isCompact_unitInterval1D
  have hf : IsRadialKernel f := isRadialKernel_gaussian_one
  have hg : IsControlFamily f A g :=
    isControlFamily_gaussian_add (fun _ p ↦ bumpTerm_zero p)
      (fun _ p ↦ continuousOn_bumpTerm p) (fun _ p ↦ monotoneOn_bumpTerm p)
      (fun _ p _ hε ↦ bumpTerm_nonneg p hε)
  have hΛsub : (Λ : Set (EuclideanSpace ℝ (Fin 1))) ⊆ convexHull ℝ A := by
    intro c hc; rw [Finset.mem_coe, Finset.mem_singleton] at hc; subst hc
    exact subset_convexHull ℝ A zero_mem_unitInterval1D
  have hΛne : Λ.Nonempty := ⟨0, Finset.mem_singleton_self 0⟩
  choose Γ' hΓ' using fun k : ℕ ↦ exists_isEpsNet hAcpt (epsSeq_pos k)
  let Γ : ℕ → Finset (EuclideanSpace ℝ (Fin 1)) := fun k ↦ insert ((epsSeq k / 2) • e0) (Γ' k)
  have hΓ : ∀ k, IsEpsNet A (epsSeq k) (Γ k) := fun k ↦
    isEpsNet_insert (half_epsSeq_mem_unitInterval1D k) (hΓ' k)
  choose q hq_feas hq_val using fun k ↦ (isGreatest_mipLower (f := f) (g := g) (Λ := Λ)
    (Γ := Γ k) (εΓ := epsSeq k) (N := 1) (Or.inl hΛne) ((hΓ k).nonempty hAne)).1
  let x : ℕ → ℝ := fun k ↦ (q k).1
  let y : ℕ → (Λ → ℕ) := fun k ↦ (q k).2
  let y₀ : Λ → ℕ := fun _ ↦ 1
  have huniv : (Finset.univ : Finset Λ) = {⟨0, Finset.mem_singleton_self 0⟩} := by
    ext d; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
    exact Subtype.ext (Finset.mem_singleton.mp d.2)
  have hy_eq : ∀ k, y k = y₀ := fun k ↦ funext fun c ↦ by
    have hc0 : c = ⟨0, Finset.mem_singleton_self 0⟩ := Subtype.ext (Finset.mem_singleton.mp c.2)
    have hsum : ∑ d : Λ, y k d = 1 := (mem_mipLowerFeasible.mp (hq_feas k)).1
    rw [huniv, Finset.sum_singleton] at hsum; rw [hc0]; exact hsum
  have hx_le : ∀ k, x k ≤ -1 := fun k ↦ by
    have hbound := (mem_mipLowerFeasible.mp (hq_feas k)).2 ((epsSeq k / 2) • e0)
      (Finset.mem_insert_self _ _)
    rw [huniv, Finset.sum_singleton] at hbound
    change x k ≤ (y k ⟨0, Finset.mem_singleton_self 0⟩ : ℝ) *
      (f (dist (0 : EuclideanSpace ℝ (Fin 1)) ((epsSeq k / 2) • e0)) -
        g 0 ((epsSeq k / 2) • e0) (epsSeq k)) at hbound
    rw [hy_eq k] at hbound
    simp only [y₀, Nat.cast_one, one_mul, g, bumpTerm_half_smul (epsSeq_pos k)] at hbound
    have hf_le : f (dist (0 : EuclideanSpace ℝ (Fin 1)) ((epsSeq k / 2) • e0)) ≤ 1 := by simp [f]
    linarith [epsSeq_pos k]
  have hx_ge : ∀ k, -3 ≤ x k := fun k ↦ by
    have hfeas_neg3 : (-3, y₀) ∈ mipLowerFeasible f g Λ (Γ k) (epsSeq k) 1 := by
      rw [mem_mipLowerFeasible]
      refine ⟨by rw [huniv, Finset.sum_singleton], fun p _ ↦ ?_⟩
      rw [huniv, Finset.sum_singleton]; simp only [y₀, Nat.cast_one, one_mul, g]
      linarith [hf.nonneg (dist_nonneg (x := (0 : EuclideanSpace ℝ (Fin 1))) (y := p)),
        bumpTerm_le_two p (epsSeq k), epsSeq_le_half k]
    have hle := (isGreatest_mipLower (f := f) (g := g) (Λ := Λ) (Γ := Γ k)
      (εΓ := epsSeq k) (N := 1) (Or.inl hΛne) ((hΓ k).nonempty hAne)).2
      (mem_image_of_mem _ hfeas_neg3)
    simpa [x, ← hq_val k] using hle
  let K : Set (ℝ × (Λ → ℕ)) := Icc (-3 : ℝ) (-1) ×ˢ {y₀}
  have hmemK : ∀ᶠ k in atTop, (x k, y k) ∈ K := Eventually.of_forall fun k ↦
    ⟨⟨hx_ge k, hx_le k⟩, mem_singleton_iff.mpr (hy_eq k)⟩
  obtain ⟨⟨xbar, ybar⟩, hxbar_mem, hclust⟩ :=
    (isCompact_Icc.prod isCompact_singleton).exists_mapClusterPt
      (Filter.tendsto_principal.mpr hmemK)
  have hinter_ge : Real.exp (-1) ≤ mipLowerInterVal f A Λ 1 := by
    have hfeas_inter : (Real.exp (-1), y₀) ∈ mipLowerInterFeasible f A Λ 1 := by
      rw [mem_mipLowerInterFeasible]
      refine ⟨by rw [huniv, Finset.sum_singleton], fun p hp ↦ ?_⟩
      rw [huniv, Finset.sum_singleton]; simp only [y₀, Nat.cast_one, one_mul]
      have hd_le : dist (0 : EuclideanSpace ℝ (Fin 1)) p ≤ 1 := by
        rw [dist_zero_left, norm_fin1, abs_of_nonneg hp.1]; exact hp.2
      simpa [f] using hf.le_of_le dist_nonneg hd_le
    exact (isGreatest_mipLowerInter hf hAne (Or.inl hΛne)).2 (mem_image_of_mem _ hfeas_inter)
  have hxbar_lt : xbar < mipLowerInterVal f A Λ 1 := by
    linarith [hxbar_mem.1.2, Real.exp_pos (-1 : ℝ)]
  exact ⟨A, f, g, Λ, epsSeq, Γ, x, y, xbar, ybar, hAne, hAcpt, hf, hg, hΛsub, hΛne,
    epsSeq_pos, tendsto_epsSeq, hΓ, fun k ↦ ⟨hq_feas k, hq_val k⟩, hclust, hxbar_lt⟩

/-- Counterexample to the literal upper-bound convergence claim under the pointwise definition of
control function families: there exist a compact nonempty set $A \subset \mathbb{R}$, radial kernel
$f$, valid pointwise control family $g$, $1$-net $\Gamma \subseteq A$, and $\varepsilon_k$-nets
$\Lambda_k \subseteq \mathrm{conv}(A)$ with $\varepsilon_k \to 0^+$ such that optimal solutions
$(x_k, y_k)$ of the upper-bound MIP (represented by ordered tuples $\omega_k$) admit a cluster
point $(\bar{x}, \bar{\omega})$ strictly above the intermediate upper-bound optimum and infeasible
for the intermediate upper-bound program. -/
theorem counterexample_upper_convergence :
    ∃ (A : Set (EuclideanSpace ℝ (Fin 1)))
      (f : ℝ → ℝ)
      (g : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → ℝ → ℝ)
      (Γ : Finset (EuclideanSpace ℝ (Fin 1)))
      (ε : ℕ → ℝ)
      (Λ : ℕ → Finset (EuclideanSpace ℝ (Fin 1)))
      (x : ℕ → ℝ)
      (y : ∀ k, Λ k → ℕ)
      (ω : ℕ → (Fin 1 → EuclideanSpace ℝ (Fin 1)))
      (xbar : ℝ)
      (ωbar : Fin 1 → EuclideanSpace ℝ (Fin 1)),
      A.Nonempty ∧
      IsCompact A ∧
      IsRadialKernel f ∧
      IsControlFamily f A g ∧
      IsEpsNet A 1 Γ ∧
      (∀ k, 0 < ε k) ∧
      Tendsto ε atTop (𝓝 0) ∧
      (∀ k, IsEpsNet (convexHull ℝ A) (ε k) (Λ k)) ∧
      (∀ k, (x k, y k) ∈ mipUpperFeasible f g (Λ k) Γ (ε k) 1 ∧
        x k = mipUpperVal f g (Λ k) Γ (ε k) 1 ∧
        multisetOfFn (ω k) = configOfWeights (Λ k) (y k)) ∧
      MapClusterPt (xbar, ωbar) atTop (fun k ↦ (x k, ω k)) ∧
      mipUpperInterVal f A Γ 1 < xbar ∧
      (xbar, multisetOfFn ωbar) ∉ mipUpperInterFeasible f A Γ 1 := by
  classical
  let A : Set (EuclideanSpace ℝ (Fin 1)) := unitInterval1D
  let f : ℝ → ℝ := fun t ↦ Real.exp (-t ^ 2)
  let g : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → ℝ → ℝ :=
    fun c _ ε ↦ ε + bumpTerm c ε
  let Γ : Finset (EuclideanSpace ℝ (Fin 1)) := {0, e0}
  have hAne : A.Nonempty := ⟨0, zero_mem_unitInterval1D⟩
  have hAcpt : IsCompact A := isCompact_unitInterval1D
  have hf : IsRadialKernel f := isRadialKernel_gaussian_one
  have hg : IsControlFamily f A g :=
    isControlFamily_gaussian_add (fun c _ ↦ bumpTerm_zero c)
      (fun c _ ↦ continuousOn_bumpTerm c) (fun c _ ↦ monotoneOn_bumpTerm c)
      (fun c _ _ hε ↦ bumpTerm_nonneg c hε)
  have hΓ : IsEpsNet A 1 Γ := by
    refine ⟨fun x hx ↦ ?_, fun p hp ↦ ?_⟩
    · rw [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact zero_mem_unitInterval1D
      · exact e0_mem_unitInterval1D
    · by_cases hp_half : p 0 ≤ 1 / 2
      · refine ⟨0, Finset.mem_insert_self _ _, ?_⟩
        rw [dist_zero_right, norm_fin1, abs_of_nonneg hp.1]; linarith
      · refine ⟨e0, Finset.mem_insert_of_mem (Finset.mem_singleton_self _), ?_⟩
        rw [dist_fin1, e0_apply, abs_of_nonpos (by linarith [hp.2])]; linarith
  have hΓne : Γ.Nonempty := ⟨0, Finset.mem_insert_self _ _⟩
  have hconvAcpt : IsCompact (convexHull ℝ A) := hAcpt.convexHull
  choose Λ' hΛ' using fun k : ℕ ↦ exists_isEpsNet hconvAcpt (epsSeq_pos k)
  let Λ : ℕ → Finset (EuclideanSpace ℝ (Fin 1)) := fun k ↦ insert ((epsSeq k / 2) • e0) (Λ' k)
  have hΛ : ∀ k, IsEpsNet (convexHull ℝ A) (epsSeq k) (Λ k) := fun k ↦
    isEpsNet_insert (subset_convexHull ℝ A (half_epsSeq_mem_unitInterval1D k)) (hΛ' k)
  have hΛne : ∀ k, (Λ k).Nonempty := fun k ↦ (hΛ k).nonempty (hAne.mono (subset_convexHull ℝ A))
  choose q hq_feas hq_val using fun k ↦ (isGreatest_mipUpper (f := f) (g := g) (Λ := Λ k)
    (Γ := Γ) (εΛ := epsSeq k) (N := 1) (Or.inl (hΛne k)) hΓne).1
  let x : ℕ → ℝ := fun k ↦ (q k).1
  let y : ∀ k, Λ k → ℕ := fun k ↦ (q k).2
  have hexists_ω : ∀ k, ∃ w : Fin 1 → EuclideanSpace ℝ (Fin 1),
      multisetOfFn w = configOfWeights (Λ k) (y k) ∧ w 0 ∈ A := fun k ↦ by
    have hcard : (configOfWeights (Λ k) (y k)).card = 1 := by
      rw [card_configOfWeights]; exact (mem_mipUpperFeasible.mp (hq_feas k)).1
    obtain ⟨c, hc_eq⟩ := Multiset.card_eq_one.mp hcard
    obtain ⟨c', _, rfl⟩ := mem_configOfWeights.1 (hc_eq ▸ Multiset.mem_singleton_self c)
    have hcA : c'.1 ∈ A := by have hK := (hΛ k).1 c'.2; rwa [convexHull_unitInterval1D] at hK
    exact ⟨fun _ ↦ c'.1, by rw [hc_eq, multisetOfFn_eq_map_univ]; simp, hcA⟩
  choose ω hω_eq hω_mem using hexists_ω
  have hx_ge : ∀ k, 2 ≤ x k := fun k ↦ by
    let ck : Λ k := ⟨(epsSeq k / 2) • e0, Finset.mem_insert_self _ _⟩
    let ycand : Λ k → ℕ := fun c ↦ if c = ck then 1 else 0
    have hcand_feas : (2, ycand) ∈ mipUpperFeasible f g (Λ k) Γ (epsSeq k) 1 := by
      rw [mem_mipUpperFeasible]
      refine ⟨by simp [ycand], fun p _ ↦ ?_⟩
      have hite : (fun c : Λ k ↦ (ycand c : ℝ) * (f (dist c.1 p) + g c.1 p (epsSeq k))) =
          fun c : Λ k ↦ if c = ck then f (dist c.1 p) + g c.1 p (epsSeq k) else 0 := by
        ext c; dsimp [ycand]; split_ifs <;> simp
      rw [hite, Finset.sum_ite_eq']; simp only [Finset.mem_univ, ↓reduceIte]
      have hb : g ck.1 p (epsSeq k) = epsSeq k + 2 := by
        dsimp [g, ck]; rw [bumpTerm_half_smul (epsSeq_pos k)]
      linarith [hf.nonneg (dist_nonneg (x := ck.1) (y := p)), epsSeq_pos k]
    have hle := (isGreatest_mipUpper (f := f) (g := g) (Λ := Λ k) (Γ := Γ)
      (εΛ := epsSeq k) (N := 1) (Or.inl (hΛne k)) hΓne).2 (mem_image_of_mem _ hcand_feas)
    simpa [x, ← hq_val k] using hle
  have hx_le : ∀ k, x k ≤ 4 := fun k ↦ by
    have hbound := (mem_mipUpperFeasible.mp (hq_feas k)).2 0 (Finset.mem_insert_self _ _)
    have hterm : ∀ c : Λ k,
        (y k c : ℝ) * (f (dist c.1 0) + g c.1 0 (epsSeq k)) ≤ (y k c : ℝ) * 4 := fun c ↦ by
      have hf_le : f (dist c.1 0) ≤ 1 := by simp [f]
      exact mul_le_mul_of_nonneg_left
        (by dsimp [g]; linarith [bumpTerm_le_two c.1 (epsSeq k), epsSeq_le_half k])
        (Nat.cast_nonneg _)
    calc x k ≤ ∑ c : Λ k, (y k c : ℝ) * (f (dist c.1 0) + g c.1 0 (epsSeq k)) := hbound
      _ ≤ ∑ c : Λ k, (y k c : ℝ) * 4 := Finset.sum_le_sum fun c _ ↦ hterm c
      _ = ((∑ c : Λ k, y k c : ℕ) : ℝ) * 4 := by rw [← Finset.sum_mul, Nat.cast_sum]
      _ = 4 := by rw [(mem_mipUpperFeasible.mp (hq_feas k)).1]; norm_num
  let K : Set (ℝ × (Fin 1 → EuclideanSpace ℝ (Fin 1))) :=
    Icc (2 : ℝ) 4 ×ˢ Set.pi Set.univ fun _ : Fin 1 ↦ A
  have hmemK : ∀ᶠ k in atTop, (x k, ω k) ∈ K := Eventually.of_forall fun k ↦
    ⟨⟨hx_ge k, hx_le k⟩, fun i _ ↦ by rw [Subsingleton.elim i 0]; exact hω_mem k⟩
  obtain ⟨⟨xbar, ωbar⟩, hxbar_mem, hclust⟩ :=
    (isCompact_Icc.prod (isCompact_univ_pi fun _ ↦ hAcpt)).exists_mapClusterPt
      (Filter.tendsto_principal.mpr hmemK)
  have hinter_le : mipUpperInterVal f A Γ 1 ≤ 1 := by
    obtain ⟨⟨x₀, C₀⟩, hC₀_feas, hx₀_eq⟩ := (isGreatest_mipUpperInter hf hAne hAcpt hΓne 1).1
    rw [← hx₀_eq]
    have hC₀_feas' := mem_mipUpperInterFeasible.mp hC₀_feas
    have h1 : x₀ ≤ potential f 0 C₀ := hC₀_feas'.2 0 (Finset.mem_insert_self _ _)
    have h2 : potential f 0 C₀ ≤ (C₀.card : ℝ) * f 0 := potential_le_card_mul_zero hf 0 C₀
    rw [(mem_multisetConfig.1 hC₀_feas'.1).1, Nat.cast_one, one_mul] at h2
    exact h1.trans (h2.trans_eq (by simp [f]))
  have hinter_lt : mipUpperInterVal f A Γ 1 < xbar := by linarith [hxbar_mem.1.1]
  have hnot_feas : (xbar, multisetOfFn ωbar) ∉ mipUpperInterFeasible f A Γ 1 := fun hfeas ↦ by
    linarith [(isGreatest_mipUpperInter hf hAne hAcpt hΓne 1).2 (mem_image_of_mem _ hfeas)]
  exact ⟨A, f, g, Γ, epsSeq, Λ, x, y, ω, xbar, ωbar, hAne, hAcpt, hf, hg, hΓ,
    epsSeq_pos, tendsto_epsSeq, hΛ, fun k ↦ ⟨hq_feas k, hq_val k, hω_eq k⟩, hclust,
    hinter_lt, hnot_feas⟩

/-- Joint non-vacuity witness on the closed unit disk in $\mathbb{R}^2$ with $N = 3$, Gaussian
kernel $f(t) = e^{-5 t^2}$, canonical control family, and mesh radius $1/2$: all main optimality,
darkest-point, bounding hierarchy, and binary reduction theorems hold simultaneously. -/
theorem nonvacuity_main_theorems :
    let A : Set (EuclideanSpace ℝ (Fin 2)) := Metric.closedBall 0 1
    let f : ℝ → ℝ := fun t ↦ Real.exp (-5 * t ^ 2)
    let g := canonicalControl (n := 2) f
    ∃ (Cstar : Multiset (EuclideanSpace ℝ (Fin 2)))
      (Λ Γ : Finset (EuclideanSpace ℝ (Fin 2))),
      Cstar ∈ multisetConfig (convexHull ℝ A) 3 ∧
      A.Nonempty ∧
      IsCompact A ∧
      IsRadialKernel f ∧
      IsControlFamily f A g ∧
      IsLocalOptimal f A Cstar ∧
      polarization f A Cstar = maxPolarization f A 3 ∧
      (∀ c ∈ Cstar, c ∈ convexHull ℝ (darkestPoints f A Cstar)) ∧
      (darkestPoints f A Cstar ∩ frontier A).Nonempty ∧
      IsOrderEpsNet (convexHull ℝ A) (1 / 2) 3 Λ ∧
      IsEpsNet (convexHull ℝ A) (1 / 2) Λ ∧
      IsEpsNet A (1 / 2) Γ ∧
      mipLowerBinaryVal f g Λ Γ (1 / 2) 3 ≤ mipLowerVal f g Λ Γ (1 / 2) 3 ∧
      mipLowerVal f g Λ Γ (1 / 2) 3 ≤ mipLowerInterVal f A Λ 3 ∧
      mipLowerInterVal f A Λ 3 ≤ maxPolarization f A 3 ∧
      maxPolarization f A 3 ≤ mipUpperInterVal f A Γ 3 ∧
      mipUpperInterVal f A Γ 3 ≤ mipUpperVal f g Λ Γ (1 / 2) 3 ∧
      mipUpperInterVal f A Γ 3 ≤ mipUpperBinaryVal f g Λ Γ (1 / 2) 3 := by
  dsimp only
  let A : Set (EuclideanSpace ℝ (Fin 2)) := Metric.closedBall 0 1
  let f : ℝ → ℝ := fun t ↦ Real.exp (-5 * t ^ 2)
  let g := canonicalControl (n := 2) f
  have hAne : A.Nonempty := Metric.nonempty_closedBall.mpr zero_le_one
  have hAcpt : IsCompact A := isCompact_closedBall 0 1
  have hf : IsRadialKernel f := isRadialKernel_gaussian (by norm_num : (0 : ℝ) < 5)
  have hg : IsControlFamily f A g :=
    isControlFamily_canonicalControl hf.continuousOn hf.antitoneOn A
  obtain ⟨Cstar, hCstar_mem, _, hCstar_max, hCstar_eq⟩ :=
    isGreatest_maxPolarization hf hAne hAcpt 3
  have hloc : IsLocalOptimal f A Cstar :=
    IsLocalOptimal.of_isGreatest hCstar_max (mem_multisetConfig.1 hCstar_mem).1
  have hCstar_ne : Cstar ≠ 0 := fun h0 ↦ by
    have hcard := (mem_multisetConfig.1 hCstar_mem).1; rw [h0] at hcard; simp at hcard
  have hnec := subset_convexHull_darkestPoints_of_isLocalOptimal hf hAne hAcpt hloc
  have hfront :=
    darkestPoints_inter_frontier_nonempty_of_isLocalOptimal hf hAne hAcpt hCstar_ne hloc
  have hhalf : (0 : ℝ) < 1 / 2 := by norm_num
  have htwo : ∃ x ∈ convexHull ℝ A, ∃ y ∈ convexHull ℝ A, x ≠ y := by
    let p₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    have hp₁A : p₁ ∈ A := by rw [Metric.mem_closedBall, dist_zero_right]; simp [p₁]
    refine ⟨0, subset_convexHull ℝ A (Metric.mem_closedBall_self zero_le_one),
      p₁, subset_convexHull ℝ A hp₁A, fun heq ↦ ?_⟩
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) heq; simp [p₁] at h0
  obtain ⟨Λ, hΛord⟩ :=
    exists_isOrderEpsNet hAcpt.convexHull (convex_convexHull ℝ A) 3 (Or.inr htwo) hhalf
  have hΛeps : IsEpsNet (convexHull ℝ A) (1 / 2) Λ :=
    isEpsNet_iff_isOrderEpsNet_one.2
      (isOrderEpsNet_iff.2 ⟨(isOrderEpsNet_iff.1 hΛord).1,
        fun p hp ↦ (by omega : 1 ≤ 3).trans ((isOrderEpsNet_iff.1 hΛord).2 p hp)⟩)
  obtain ⟨Γ, hΓ⟩ := exists_isEpsNet hAcpt hhalf
  have hbin_lo := mipLowerBinaryVal_le_mipLowerVal (f := f) (g := g) (εΓ := 1 / 2)
    (hΛord.le_card (hAne.mono (subset_convexHull ℝ A))) (hΓ.nonempty hAne)
  obtain ⟨hh1, hh2, hh3, hh4⟩ := mip_hierarchy hf hAne hAcpt hg hhalf hhalf hΛeps hΓ 3
  have hbin_hi := mipUpperInterVal_le_mipUpperBinaryVal hf hAne hAcpt hg hhalf hΛord hΓ
  exact ⟨Cstar, Λ, Γ, hCstar_mem, hAne, hAcpt, hf, hg, hloc, hCstar_eq, hnec, hfront,
    hΛord, hΛeps, hΓ, hbin_lo, hh1, hh2, hh3, hh4, hbin_hi⟩

end Papers.arxiv_2303_10101
