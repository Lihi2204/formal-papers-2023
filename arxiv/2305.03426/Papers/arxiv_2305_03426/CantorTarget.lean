module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nguyen Viet Hung, Mai The Duy, and
   Vu Thi Hong Thanh, "The R-IFSs and their attractors", arXiv:2305.03426 (2023-05-05),
   https://arxiv.org/abs/2305.03426v1. Original paper copyright (c) 2023 the authors,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement
   by the original authors is implied. See README.md. -/

public import Mathlib.NumberTheory.Real.Irrational
public import Mathlib.Topology.Instances.CantorSet
public import Papers.arxiv_2305_03426.Examples

import Mathlib.Topology.Instances.AddCircle.DenseSubgroup
import TauCeti.Geometry.Euclidean.Circle

/-!
# The Cantor Target and Its R-IFS Representation

Formalization of irrational planar rotation density on circles, the Cantor target set
$C = \{z \in \mathbb{R}^2 : \|z\| \in F\}$, and the first half of Proposition 1 from
Nguyen Viet Hung, Mai The Duy, and Vu Thi Hong Thanh, *The R-IFSs and their attractors*
(`arXiv:2305.03426`, 2023-05-05).

## Main declarations

- **Irrational planar rotation density**:
  `Papers.arxiv_2305_03426.denseRange_planarRot_iterate_of_irrational`.
- **Cantor target and R-IFS representation**:
  `Papers.arxiv_2305_03426.cantorTarget`,
  `Papers.arxiv_2305_03426.cantorTarget_eq_biUnion_sphere`,
  `Papers.arxiv_2305_03426.isCompact_cantorTarget`,
  `Papers.arxiv_2305_03426.cantorTargetR`, `Papers.arxiv_2305_03426.cantorTargetF`,
  `Papers.arxiv_2305_03426.isRIFS_cantorTarget`,
  `Papers.arxiv_2305_03426.minimalInvariantSet_cantorTarget_eq`.

## Source correspondence

- Cantor target definition (`The_RIFS_paper.tex`, lines 246–258):
  `Papers.arxiv_2305_03426.cantorTarget`,
  `Papers.arxiv_2305_03426.cantorTarget_eq_biUnion_sphere`.
- Proposition 1, R-IFS characterization of the Cantor target (`The_RIFS_paper.tex`, lines 282–284):
  `Papers.arxiv_2305_03426.minimalInvariantSet_cantorTarget_eq`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2305_03426

open Filter Set Topology
open scoped NNReal Topology

section IrrationalRotationDensity

private lemma add_mem_closure_range_nsmul {p : ℝ} {a : AddCircle p} {u v : AddCircle p}
    (hu : u ∈ closure (Set.range fun n : ℕ ↦ (n : ℕ) • a))
    (hv : v ∈ closure (Set.range fun n : ℕ ↦ (n : ℕ) • a)) :
    u + v ∈ closure (Set.range fun n : ℕ ↦ (n : ℕ) • a) := by
  rw [mem_closure_iff] at hu hv ⊢
  intro W hW huvW
  obtain ⟨U, V, hU, hV, huU, hvV, hUV⟩ :=
    isOpen_prod_iff.mp (continuous_add.isOpen_preimage W hW) u v huvW
  obtain ⟨_, hmU, ⟨m, rfl⟩⟩ := hu U hU huU
  obtain ⟨_, hnV, ⟨n, rfl⟩⟩ := hv V hV hvV
  refine ⟨(m + n) • a, ?_, ⟨m + n, rfl⟩⟩
  rw [add_nsmul]
  exact hUV (mk_mem_prod hmU hnV)

private lemma denseRange_nsmul_addCircle {p : ℝ} [Fact (0 < p)] {a : AddCircle p}
    (ha : DenseRange (· • a : ℤ → AddCircle p)) :
    DenseRange (fun n : ℕ ↦ (n : ℕ) • a) := by
  let S : Set (AddCircle p) := closure (Set.range fun n : ℕ ↦ (n : ℕ) • a)
  have hzero : (0 : AddCircle p) ∈ S := subset_closure ⟨0, zero_nsmul a⟩
  have hpos : ∀ m : ℕ, (m : ℕ) • a ∈ S := fun m ↦ subset_closure ⟨m, rfl⟩
  have hneg_one : -a ∈ S := by
    obtain ⟨y, φ, hφ_mono, hφ_lim⟩ :=
      CompactSpace.tendsto_subseq (fun n : ℕ ↦ (n : ℕ) • a)
    have hdiff_lim :
        Tendsto (fun k ↦ ((φ (k + 1) - φ k - 1 : ℕ) : ℕ) • a) atTop (𝓝 (-a)) := by
      have hsub := hφ_lim.comp (tendsto_add_atTop_nat 1)
      have h1 : Tendsto (fun k ↦ (φ (k + 1) : ℕ) • a - (φ k : ℕ) • a - a)
          atTop (𝓝 (y - y - a)) := (hsub.sub hφ_lim).sub tendsto_const_nhds
      rw [sub_self, zero_sub] at h1
      refine h1.congr fun k ↦ ?_
      have hle : φ k + 1 ≤ φ (k + 1) := hφ_mono (Nat.lt_succ_self k)
      have hsplit : φ (k + 1) = (φ (k + 1) - φ k - 1) + 1 + φ k := by omega
      have hnsmul : (φ (k + 1) : ℕ) • a =
          ((φ (k + 1) - φ k - 1 : ℕ) : ℕ) • a + a + (φ k : ℕ) • a := by
        calc (φ (k + 1) : ℕ) • a = ((φ (k + 1) - φ k - 1) + 1 + φ k) • a := by rw [← hsplit]
          _ = ((φ (k + 1) - φ k - 1) + 1) • a + (φ k : ℕ) • a := add_nsmul _ _ _
          _ = ((φ (k + 1) - φ k - 1 : ℕ) : ℕ) • a + a + (φ k : ℕ) • a := by
              rw [add_nsmul, one_nsmul]
      rw [hnsmul]
      abel
    exact isClosed_closure.mem_of_tendsto hdiff_lim
      (Eventually.of_forall fun k ↦ subset_closure ⟨φ (k + 1) - φ k - 1, rfl⟩)
  have hneg : ∀ m : ℕ, -((m : ℕ) • a) ∈ S := fun m ↦ by
    induction m with
    | zero => simpa only [zero_nsmul, neg_zero] using hzero
    | succ m ih =>
      have heq : -(((m + 1 : ℕ) : ℕ) • a) = -((m : ℕ) • a) + (-a) := by
        rw [succ_nsmul]; abel
      rw [heq]; exact add_mem_closure_range_nsmul ih hneg_one
  have hzrange : Set.range (· • a : ℤ → AddCircle p) ⊆ S := by
    rintro _ ⟨k, rfl⟩
    cases k with
    | ofNat m => simpa only [Int.ofNat_eq_natCast, natCast_zsmul] using hpos m
    | negSucc m => simpa only [negSucc_zsmul] using hneg (m + 1)
  intro x
  have hx : x ∈ closure S := closure_mono hzrange (ha x)
  rwa [closure_closure] at hx

private lemma planarRot_circleSphereHomeomorph (θ t : ℝ) :
    planarRot θ (TauCeti.circleSphereHomeomorph (t : AddCircle (2 * Real.pi)) :
      EuclideanSpace ℝ (Fin 2)) =
      (TauCeti.circleSphereHomeomorph ((t + θ : ℝ) : AddCircle (2 * Real.pi)) :
        EuclideanSpace ℝ (Fin 2)) := by
  ext i
  fin_cases i
  · change (planarRot θ (TauCeti.circleSphereHomeomorph (t : AddCircle (2 * Real.pi)) :
        EuclideanSpace ℝ (Fin 2))) 0 =
      (TauCeti.circleSphereHomeomorph ((t + θ : ℝ) : AddCircle (2 * Real.pi)) :
        EuclideanSpace ℝ (Fin 2)) 0
    rw [TauCeti.circleSphereHomeomorph_coe, TauCeti.circleSphereHomeomorph_coe,
      planarRot_apply_zero, Real.cos_add]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  · change (planarRot θ (TauCeti.circleSphereHomeomorph (t : AddCircle (2 * Real.pi)) :
        EuclideanSpace ℝ (Fin 2))) 1 =
      (TauCeti.circleSphereHomeomorph ((t + θ : ℝ) : AddCircle (2 * Real.pi)) :
        EuclideanSpace ℝ (Fin 2)) 1
    rw [TauCeti.circleSphereHomeomorph_coe, TauCeti.circleSphereHomeomorph_coe,
      planarRot_apply_one, Real.sin_add]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    ring

private lemma circleSphereHomeomorph_add (t₀ : AddCircle (2 * Real.pi)) (θ : ℝ) :
    (TauCeti.circleSphereHomeomorph (t₀ + (θ : AddCircle (2 * Real.pi))) :
      EuclideanSpace ℝ (Fin 2)) =
      planarRot θ (TauCeti.circleSphereHomeomorph t₀ : EuclideanSpace ℝ (Fin 2)) := by
  induction t₀ using QuotientAddGroup.induction_on with
  | H t =>
    rw [← AddCircle.coe_add, planarRot_circleSphereHomeomorph]

private lemma planarRot_iterate_smul_circleSphereHomeomorph (α r : ℝ)
    (t₀ : AddCircle (2 * Real.pi)) (n : ℕ) :
    (planarRot (2 * Real.pi * α))^[n]
        (r • (TauCeti.circleSphereHomeomorph t₀ : EuclideanSpace ℝ (Fin 2))) =
      r • (TauCeti.circleSphereHomeomorph
        (t₀ + (n : ℕ) • ((2 * Real.pi * α : ℝ) : AddCircle (2 * Real.pi))) :
          EuclideanSpace ℝ (Fin 2)) := by
  rw [planarRot_iterate]
  have hlin : IsLinearMap ℝ (planarRot ((n : ℝ) * (2 * Real.pi * α))) :=
    ⟨fun x y ↦ by
      apply e2EquivComplex.injective; simp only [map_add, e2EquivComplex_planarRot, mul_add],
    fun c x ↦ by
      apply e2EquivComplex.injective
      simp only [map_smul, e2EquivComplex_planarRot, Complex.real_smul]; ring⟩
  have hcoe :
      (((n : ℝ) * (2 * Real.pi * α) : ℝ) : AddCircle (2 * Real.pi)) =
        (n : ℕ) • ((2 * Real.pi * α : ℝ) : AddCircle (2 * Real.pi)) := by
    rw [← nsmul_eq_mul, QuotientAddGroup.mk_nsmul]
  rw [hlin.map_smul, ← circleSphereHomeomorph_add, hcoe]

/-- For any irrational $\alpha \in \mathbb{R} \setminus \mathbb{Q}$ and any point
$z \in \mathbb{R}^2$ on the circle $S(0, r)$ ($r \ge 0$), the forward orbit
$\{(R_{2\pi\alpha})^n(z) : n \in \mathbb{N}\}$ is dense in $S(0, r)$. -/
theorem denseRange_planarRot_iterate_of_irrational {α r : ℝ} (hα : Irrational α) (hr : 0 ≤ r)
    {z : EuclideanSpace ℝ (Fin 2)} (hz : ‖z‖ = r) :
    Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) r ⊆
      closure (Set.range fun n : ℕ ↦ (planarRot (2 * Real.pi * α))^[n] z) := by
  rcases hr.eq_or_lt with rfl | hrpos
  · have hz0 : z = 0 := norm_eq_zero.mp hz
    subst hz0
    intro w hw
    rw [Metric.mem_sphere, dist_zero_right, norm_eq_zero] at hw
    subst hw
    exact subset_closure ⟨0, rfl⟩
  · have : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
    have hirr_div : Irrational ((2 * Real.pi * α) / (2 * Real.pi)) := by
      simpa only [mul_div_cancel_left₀ _ Real.two_pi_pos.ne'] using hα
    have hdense_circle :
        DenseRange (fun n : ℕ ↦ (n : ℕ) • ((2 * Real.pi * α : ℝ) : AddCircle (2 * Real.pi))) :=
      denseRange_nsmul_addCircle (AddCircle.denseRange_zsmul_coe_iff.mpr hirr_div)
    have hz1 : r⁻¹ • z ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
      rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr),
        hz, inv_mul_cancel₀ hrpos.ne']
    let t₀ : AddCircle (2 * Real.pi) := TauCeti.circleSphereHomeomorph.symm ⟨r⁻¹ • z, hz1⟩
    have hz_eq : z = r • (TauCeti.circleSphereHomeomorph t₀ : EuclideanSpace ℝ (Fin 2)) := by
      have h1 : (TauCeti.circleSphereHomeomorph t₀ : EuclideanSpace ℝ (Fin 2)) = r⁻¹ • z :=
        congrArg Subtype.val (TauCeti.circleSphereHomeomorph.apply_symm_apply ⟨r⁻¹ • z, hz1⟩)
      rw [h1, smul_smul, mul_inv_cancel₀ hrpos.ne', one_smul]
    let φ : AddCircle (2 * Real.pi) → EuclideanSpace ℝ (Fin 2) :=
      fun t ↦ r • (TauCeti.circleSphereHomeomorph t : EuclideanSpace ℝ (Fin 2))
    have hφ_cont : Continuous φ := by
      dsimp only [φ]
      fun_prop
    have hdense_shift :
        DenseRange (fun n : ℕ ↦
          t₀ + (n : ℕ) • ((2 * Real.pi * α : ℝ) : AddCircle (2 * Real.pi))) :=
      (Homeomorph.addLeft t₀).surjective.denseRange.comp hdense_circle
        (Homeomorph.addLeft t₀).continuous
    have hrange_eq :
        (Set.range fun n : ℕ ↦ (planarRot (2 * Real.pi * α))^[n] z) =
          φ '' Set.range (fun n : ℕ ↦
            t₀ + (n : ℕ) • ((2 * Real.pi * α : ℝ) : AddCircle (2 * Real.pi))) := by
      ext y; simp only [Set.mem_range, Set.mem_image]
      constructor
      · rintro ⟨n, rfl⟩
        exact ⟨_, ⟨n, rfl⟩,
          by rw [hz_eq, planarRot_iterate_smul_circleSphereHomeomorph]⟩
      · rintro ⟨_, ⟨n, rfl⟩, rfl⟩
        exact ⟨n, by rw [hz_eq, planarRot_iterate_smul_circleSphereHomeomorph]⟩
    intro w hw
    rw [Metric.mem_sphere, dist_zero_right] at hw
    have hw1 : r⁻¹ • w ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
      rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr),
        hw, inv_mul_cancel₀ hrpos.ne']
    let tw : AddCircle (2 * Real.pi) := TauCeti.circleSphereHomeomorph.symm ⟨r⁻¹ • w, hw1⟩
    have hw_eq : φ tw = w := by
      have h1 : (TauCeti.circleSphereHomeomorph tw : EuclideanSpace ℝ (Fin 2)) = r⁻¹ • w :=
        congrArg Subtype.val (TauCeti.circleSphereHomeomorph.apply_symm_apply ⟨r⁻¹ • w, hw1⟩)
      dsimp only [φ]; rw [h1, smul_smul, mul_inv_cancel₀ hrpos.ne', one_smul]
    rw [hrange_eq, ← hw_eq]
    refine image_closure_subset_closure_image hφ_cont ⟨_, ?_, rfl⟩
    rw [hdense_shift.closure_eq]
    exact mem_univ tw

end IrrationalRotationDensity

section CantorTargetDefinition

/-- The Cantor target $C = \{z \in \mathbb{R}^2 : \|z\| \in F\}$ obtained by rotating the
middle-third Cantor set $F \subset [0, 1]$ around the origin in $\mathbb{R}^2$. -/
def cantorTarget : Set (EuclideanSpace ℝ (Fin 2)) :=
  {z | ‖z‖ ∈ cantorSet}

/-- Definitional equality for `Papers.arxiv_2305_03426.cantorTarget`. -/
lemma cantorTarget_def :
    cantorTarget = {z : EuclideanSpace ℝ (Fin 2) | ‖z‖ ∈ cantorSet} :=
  rfl

/-- Membership characterization for `Papers.arxiv_2305_03426.cantorTarget`. -/
@[simp, grind =]
lemma mem_cantorTarget_iff {z : EuclideanSpace ℝ (Fin 2)} :
    z ∈ cantorTarget ↔ ‖z‖ ∈ cantorSet :=
  Iff.rfl

/-- The origin $0 \in \mathbb{R}^2$ belongs to `Papers.arxiv_2305_03426.cantorTarget`. -/
lemma zero_mem_cantorTarget : (0 : EuclideanSpace ℝ (Fin 2)) ∈ cantorTarget := by
  simpa only [mem_cantorTarget_iff, norm_zero] using zero_mem_cantorSet

/-- Every circle $S(0, r)$ with $r \in \mathrm{cantorSet}$ is contained in
`Papers.arxiv_2305_03426.cantorTarget`. -/
lemma sphere_subset_cantorTarget {r : ℝ} (hr : r ∈ cantorSet) :
    Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) r ⊆ cantorTarget := fun z hz ↦ by
  rw [Metric.mem_sphere, dist_zero_right] at hz
  rw [mem_cantorTarget_iff, hz]
  exact hr

/-- The Cantor target equals the union $\bigcup_{r \in F} S(0, r)$ of concentric circles centered
at the origin with radii in the middle-third Cantor set $F$. -/
theorem cantorTarget_eq_biUnion_sphere :
    cantorTarget = ⋃ r ∈ cantorSet, Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) r := by
  ext z
  simp only [mem_cantorTarget_iff, Set.mem_iUnion, Metric.mem_sphere, dist_zero_right]
  exact ⟨fun hz ↦ ⟨‖z‖, hz, rfl⟩, fun ⟨_, hr, hzr⟩ ↦ hzr ▸ hr⟩

/-- The Cantor target `Papers.arxiv_2305_03426.cantorTarget` is compact in $\mathbb{R}^2$. -/
theorem isCompact_cantorTarget : IsCompact cantorTarget := by
  have hsub : cantorTarget ⊆ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 := fun z hz ↦ by
    rw [Metric.mem_closedBall, dist_zero_right]
    exact (cantorSet_subset_unitInterval hz).2
  exact (isCompact_closedBall 0 1).of_isClosed_subset
    (isClosed_cantorSet.preimage continuous_norm) hsub

/-- The single rotation $g(z) = R_{2\pi\alpha}(z)$ of the Cantor-target R-IFS. -/
noncomputable def cantorTargetR (α : ℝ) :
    Fin 1 → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
  fun _ ↦ planarRot (2 * Real.pi * α)

/-- Definitional equality for `Papers.arxiv_2305_03426.cantorTargetR`. -/
lemma cantorTargetR_def (α : ℝ) :
    cantorTargetR α = fun _ ↦ planarRot (2 * Real.pi * α) :=
  rfl

/-- Evaluation of `Papers.arxiv_2305_03426.cantorTargetR`. -/
@[simp, grind =]
lemma cantorTargetR_apply (α : ℝ) (i : Fin 1) (z : EuclideanSpace ℝ (Fin 2)) :
    cantorTargetR α i z = planarRot (2 * Real.pi * α) z :=
  rfl

/-- The two radial contractions $f_1(x, y) = (\|(x, y)\|/3, 0)$ and
$f_2(x, y) = (\|(x, y)\|/3 + 2/3, 0)$ of the Cantor-target R-IFS. -/
noncomputable def cantorTargetF :
    Fin 2 → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)
  | 0 => fun z ↦ (‖z‖ / 3) • EuclideanSpace.single 0 1
  | 1 => fun z ↦ (‖z‖ / 3 + 2 / 3) • EuclideanSpace.single 0 1

/-- Evaluation of `Papers.arxiv_2305_03426.cantorTargetF` at branch `0`. -/
@[simp] lemma cantorTargetF_zero (z : EuclideanSpace ℝ (Fin 2)) :
    cantorTargetF 0 z = (‖z‖ / 3) • EuclideanSpace.single 0 1 := rfl

/-- Evaluation of `Papers.arxiv_2305_03426.cantorTargetF` at branch `1`. -/
@[simp] lemma cantorTargetF_one (z : EuclideanSpace ℝ (Fin 2)) :
    cantorTargetF 1 z = (‖z‖ / 3 + 2 / 3) • EuclideanSpace.single 0 1 := rfl

lemma isBanachContractionWith_radialSingle (c : ℝ) :
    IsBanachContractionWith (1 / 3)
      (fun z : EuclideanSpace ℝ (Fin 2) ↦ (‖z‖ / 3 + c) • EuclideanSpace.single 0 1) := by
  refine isBanachContractionWith_iff.mpr ⟨by norm_num, by norm_num, fun x y ↦ ?_⟩
  rw [dist_eq_norm, ← sub_smul, norm_smul, PiLp.norm_single, Real.norm_eq_abs, norm_one, mul_one,
    show ‖x‖ / 3 + c - (‖y‖ / 3 + c) = (‖x‖ - ‖y‖) / 3 by ring, abs_div,
    abs_of_pos (by norm_num : (0 : ℝ) < 3), div_eq_inv_mul, one_div]
  exact mul_le_mul_of_nonneg_left (abs_norm_sub_norm_le x y) (by norm_num)

/-- For every $\alpha \in \mathbb{R}$, `(cantorTargetR α, cantorTargetF)` forms a valid R-IFS on
$\mathbb{R}^2$. -/
theorem isRIFS_cantorTarget (α : ℝ) : IsRIFS (cantorTargetR α) cantorTargetF := by
  refine isRIFS_iff.mpr ⟨by omega, inferInstance, inferInstance, inferInstance, inferInstance,
    fun _ ↦ ⟨isometry_planarRot _, planarRot_map_zero _⟩, fun j ↦ ?_⟩
  fin_cases j
  · have heq : cantorTargetF 0 =
        fun z : EuclideanSpace ℝ (Fin 2) ↦ (‖z‖ / 3 + 0) • EuclideanSpace.single 0 1 := by
      funext z; simp
    rw [Fin.zero_eta, heq]
    exact (isBanachContractionWith_radialSingle 0).isBanachContraction
  · rw [Fin.mk_one]
    exact (isBanachContractionWith_radialSingle (2 / 3)).isBanachContraction

lemma cantorSet_div_three_mem {r : ℝ} (hr : r ∈ cantorSet) : r / 3 ∈ cantorSet := by
  rw [cantorSet_eq_union_halves]
  exact Or.inl ⟨r, hr, rfl⟩

lemma cantorSet_div_three_add_two_thirds_mem {r : ℝ} (hr : r ∈ cantorSet) :
    r / 3 + 2 / 3 ∈ cantorSet := by
  rw [cantorSet_eq_union_halves]
  exact Or.inr ⟨r, hr, by ring⟩

lemma one_mem_cantorSet : (1 : ℝ) ∈ cantorSet := by
  have hseq : ∀ n : ℕ, 1 - (1 / 3 : ℝ) ^ n ∈ cantorSet := fun n ↦ by
    induction n with
    | zero => simpa only [pow_zero, sub_self] using zero_mem_cantorSet
    | succ n ih =>
      have heq : 1 - (1 / 3 : ℝ) ^ (n + 1) = (1 - (1 / 3 : ℝ) ^ n) / 3 + 2 / 3 := by
        rw [pow_succ']; ring
      rw [heq]; exact cantorSet_div_three_add_two_thirds_mem ih
  have htend : Tendsto (fun n : ℕ ↦ 1 - (1 / 3 : ℝ) ^ n) atTop (𝓝 1) := by
    have h1 := (tendsto_const_nhds (x := (1 : ℝ))).sub
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num : (1 / 3 : ℝ) < 1))
    simpa only [sub_zero] using h1
  exact isClosed_cantorSet.mem_of_tendsto htend (Eventually.of_forall hseq)

/-- Any nonempty closed subset $R_0 \subseteq \mathbb{R}$ invariant under $t \mapsto t / 3$ and
$t \mapsto t / 3 + 2 / 3$ contains `cantorSet`. -/
theorem cantorSet_subset_of_closed_affine_mapsTo {R₀ : Set ℝ} (hR₀ne : R₀.Nonempty)
    (hR₀cl : IsClosed R₀) (h0 : MapsTo (fun t ↦ t / 3) R₀ R₀)
    (h1 : MapsTo (fun t ↦ t / 3 + 2 / 3) R₀ R₀) :
    cantorSet ⊆ R₀ := by
  obtain ⟨r₀, hr₀⟩ := hR₀ne
  let M : ℝ := max 1 |r₀|
  have happrox : ∀ (n : ℕ) {s : ℝ}, s ∈ preCantorSet n →
      ∃ t ∈ R₀, |s - t| ≤ (1 / 3 : ℝ) ^ n * (2 * M) := by
    intro n
    induction n with
    | zero =>
      intro s hs
      rw [preCantorSet_zero, mem_Icc] at hs
      refine ⟨r₀, hr₀, ?_⟩
      simp only [pow_zero, one_mul]
      have hs_abs : |s| ≤ M := (abs_le.mpr ⟨by linarith [hs.1], hs.2⟩).trans (le_max_left 1 |r₀|)
      have hr_abs : |r₀| ≤ M := le_max_right 1 |r₀|
      calc |s - r₀| ≤ |s| + |r₀| := abs_sub s r₀
        _ ≤ M + M := add_le_add hs_abs hr_abs
        _ = 2 * M := by ring
    | succ n ih =>
      intro s hs
      rw [preCantorSet_succ, mem_union] at hs
      rcases hs with ⟨s', hs', rfl⟩ | ⟨s', hs', rfl⟩
      · obtain ⟨t', ht', hdist⟩ := ih hs'
        refine ⟨t' / 3, h0 ht', ?_⟩
        rw [← sub_div, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 3), div_eq_inv_mul, ← one_div,
          pow_succ', mul_assoc]
        exact mul_le_mul_of_nonneg_left hdist (by norm_num : (0 : ℝ) ≤ 1 / 3)
      · obtain ⟨t', ht', hdist⟩ := ih hs'
        refine ⟨t' / 3 + 2 / 3, h1 ht', ?_⟩
        have heq : (2 + s') / 3 - (t' / 3 + 2 / 3) = (s' - t') / 3 := by ring
        rw [heq, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 3), div_eq_inv_mul, ← one_div,
          pow_succ', mul_assoc]
        exact mul_le_mul_of_nonneg_left hdist (by norm_num : (0 : ℝ) ≤ 1 / 3)
  intro r hr
  rw [← hR₀cl.closure_eq, Metric.mem_closure_iff]
  intro ε hε
  have hpow : Tendsto (fun n : ℕ ↦ (1 / 3 : ℝ) ^ n * (2 * M)) atTop (𝓝 0) := by
    have h0 := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num : (1 / 3 : ℝ) < 1)
    simpa only [zero_mul] using h0.mul_const (2 * M)
  obtain ⟨n, hn⟩ := (hpow.eventually (Iio_mem_nhds hε)).exists
  obtain ⟨t, htR₀, hdist⟩ := happrox n (mem_iInter.mp hr n)
  exact ⟨t, htR₀, by rw [Real.dist_eq]; exact hdist.trans_lt hn⟩

/-- For any irrational $\alpha \in \mathbb{R} \setminus \mathbb{Q}$, the minimal invariant set of
`(cantorTargetR α, cantorTargetF)` equals the Cantor target `cantorTarget`. -/
theorem minimalInvariantSet_cantorTarget_eq {α : ℝ} (hα : Irrational α) :
    minimalInvariantSet (cantorTargetR α) cantorTargetF = cantorTarget := by
  have hrifs := isRIFS_cantorTarget α
  refine Subset.antisymm ?_ ?_
  · refine minimalInvariantSet_subset_of_closed_mapsTo hrifs
      ⟨0, zero_mem_cantorTarget⟩ isCompact_cantorTarget.isClosed ?_ ?_
    · intro i z hz
      rw [mem_cantorTarget_iff, cantorTargetR_apply, norm_planarRot]
      exact hz
    · intro j z hz
      fin_cases j
      · rw [Fin.zero_eta, mem_cantorTarget_iff, cantorTargetF_zero, norm_smul, PiLp.norm_single,
          Real.norm_of_nonneg (div_nonneg (norm_nonneg z) (by norm_num)), norm_one, mul_one]
        exact cantorSet_div_three_mem hz
      · rw [Fin.mk_one, mem_cantorTarget_iff, cantorTargetF_one, norm_smul, PiLp.norm_single,
          Real.norm_of_nonneg (by positivity), norm_one, mul_one]
        exact cantorSet_div_three_add_two_thirds_mem hz
  · let X₀ : Set (EuclideanSpace ℝ (Fin 2)) :=
      minimalInvariantSet (cantorTargetR α) cantorTargetF
    have hX₀_inv : IsInvariantSet (Sum.elim (cantorTargetR α) cantorTargetF) X₀ :=
      isInvariantSet_minimalInvariantSet hrifs
    have hX₀_cpt : IsCompact X₀ := isCompact_minimalInvariantSet hrifs
    let R₀ : Set ℝ := norm '' X₀
    have hR₀ne : R₀.Nonempty := hX₀_inv.nonempty.image norm
    have hR₀cl : IsClosed R₀ := (hX₀_cpt.image continuous_norm).isClosed
    have hR₀_0 : MapsTo (fun t ↦ t / 3) R₀ R₀ := by
      rintro _ ⟨z, hz, rfl⟩
      have hf0 : cantorTargetF 0 z ∈ X₀ := by
        rw [← hX₀_inv.setHutchinsonOp_eq]
        exact Dynamics.image_subset_setHutchinsonOp _ _ (Sum.inr 0) ⟨z, hz, rfl⟩
      refine ⟨cantorTargetF 0 z, hf0, ?_⟩
      rw [cantorTargetF_zero, norm_smul, PiLp.norm_single,
        Real.norm_of_nonneg (div_nonneg (norm_nonneg z) (by norm_num)), norm_one, mul_one]
    have hR₀_1 : MapsTo (fun t ↦ t / 3 + 2 / 3) R₀ R₀ := by
      rintro _ ⟨z, hz, rfl⟩
      have hf1 : cantorTargetF 1 z ∈ X₀ := by
        rw [← hX₀_inv.setHutchinsonOp_eq]
        exact Dynamics.image_subset_setHutchinsonOp _ _ (Sum.inr 1) ⟨z, hz, rfl⟩
      refine ⟨cantorTargetF 1 z, hf1, ?_⟩
      rw [cantorTargetF_one, norm_smul, PiLp.norm_single,
        Real.norm_of_nonneg (by positivity), norm_one, mul_one]
    have hcantor_sub : cantorSet ⊆ R₀ :=
      cantorSet_subset_of_closed_affine_mapsTo hR₀ne hR₀cl hR₀_0 hR₀_1
    intro z hz
    obtain ⟨w, hwX₀, hwnorm⟩ := hcantor_sub hz
    have horbit_sub :
        (Set.range fun n : ℕ ↦ (planarRot (2 * Real.pi * α))^[n] w) ⊆ X₀ := by
      rintro _ ⟨n, rfl⟩
      induction n with
      | zero => exact hwX₀
      | succ n ih =>
        dsimp only
        rw [Function.iterate_succ_apply', ← hX₀_inv.setHutchinsonOp_eq]
        exact Dynamics.image_subset_setHutchinsonOp _ _ (Sum.inl 0) ⟨_, ih, rfl⟩
    have hz_sph : z ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) ‖z‖ := by
      rw [Metric.mem_sphere, dist_zero_right]
    have hcl := (denseRange_planarRot_iterate_of_irrational hα (norm_nonneg z) hwnorm) hz_sph
    change z ∈ X₀
    rw [← hX₀_inv.isClosed.closure_eq]
    exact closure_mono horbit_sub hcl

end CantorTargetDefinition

end Papers.arxiv_2305_03426
