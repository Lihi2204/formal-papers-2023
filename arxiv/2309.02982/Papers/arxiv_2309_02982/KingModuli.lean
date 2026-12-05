module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Brian Makonzi, "Deformations and
   Simultaneous Resolution of Determinantal Surfaces", arXiv:2309.02982,
   https://arxiv.org/abs/2309.02982, DOI: https://doi.org/10.1093/qmath/haaf044. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.AlgebraicGeometry.Stability.QuiverKing
public import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Basic
public import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Scheme
public import Papers.arxiv_2309_02982.InvariantRing
public import Papers.arxiv_2309_02982.QuiverAlgebras
public import TauCeti.RingTheory.GradedAlgebra.Homogeneous.Quotient

import Mathlib.RingTheory.Ideal.Operations
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# King Stability, GIT `Proj` Moduli Schemes, and Standard Affine Covers

Formalizes the generic King stability parameter `ϑ₀` on the doubled 3-arm star quiver `Q`,
Wemyss's path-reachability stability criterion for dimension vector `(1, …, 1)`, the
`ℕ`-graded semi-invariant algebras and GIT `Proj` moduli schemes `moduliRecon` and
`moduliDeformed`, the standard spanning-tree charts `V^1_{i,j}, V^2_{i,j}, V^3_{i,j}`, and the
complete open covering theorems (`arXiv:2309.02982`) under standard Lean axioms.

## Main declarations

* `kingWeight`, `kingWeightDoubled`, `isKingStable_iff_exists_nonzero_path_from_top`: King
  stability parameter `ϑ₀` and the reachability criterion on `TauCeti.IsKingStable`.
* `semiInvSubalgebra`, `semiInvGrading`, `instGradedAlgebraSemiInvGrading`,
  `semiInvGradingZeroEquiv`: `ℕ`-graded semi-invariant subalgebra along the `ϑ₀`-ray.
* `reconSemiInvRing`, `reconSemiInvGrading`, `moduliRecon`,
  `deformedSemiInvRing`, `deformedSemiInvGrading`, `moduliDeformed`:
  GIT `Proj` moduli schemes for the undeformed and deformed reconstruction algebras.
* `ChartIndex`, `chartTreeArrows`, `chartTreePath`, `chartTreeVertexPoly`, `chartSectionPoly`,
  `chartSectionRecon`, `chartSectionDeformed`, `chartOpenRecon`, `chartOpenDeformed`:
  spanning-tree sections and standard basic opens `V^1_{i,j}, V^2_{i,j}, V^3_{i,j}`.
* `exists_chartIndex_of_reachable`, `reachable_of_monomialWeight_eq_nsmul_kingWeight`,
  `exists_pow_mem_span_chartSections_recon`, `exists_pow_mem_span_chartSections_deformed`,
  `lemma_cover_moduliRecon`, `lemma_cover_moduliDeformed`,
  `exists_chartIndex_of_isKingStable`: covering theorems and point-level chart membership.

## Source correspondence

Compiled `DEFORMATIONS_AND_SIMULTANEOUS_RESOLUTION_OF_DETERMINANTAL_SURFACES.tex`
(`arXiv:2309.02982v2`):

* `\label{ModuliofReconAlg}`: `kingWeight`, `moduliRecon`, `ChartIndex`, `chartOpenRecon`.
* `\label{Cover}`: `isKingStable_iff_exists_nonzero_path_from_top`,
  `exists_chartIndex_of_reachable`, `lemma_cover_moduliRecon`,
  `exists_chartIndex_of_isKingStable`.
* `\label{modulicoverDeformed}` (covering part): `moduliDeformed`, `chartOpenDeformed`,
  `lemma_cover_moduliDeformed`.
-/

@[expose] public section

namespace Papers.arxiv_2309_02982

universe u

/-! ### King Stability Parameter `ϑ₀` and Wemyss Criterion -/

section KingStability
/-- Generic King stability character `ϑ₀` equal to `-(|Q₀| - 1)` at `.top` and `1` elsewhere. -/
def kingWeight (p : Fin 3 → ℕ) : WeightMap p
  | .top => -((Fintype.card (StarVertex p) - 1 : ℕ) : ℤ) | .bot => 1 | .arm _ _ => 1
/-- Value of `kingWeight` at `.top`. -/
@[simp] theorem kingWeight_top (p : Fin 3 → ℕ) :
    kingWeight p .top = -((Fintype.card (StarVertex p) - 1 : ℕ) : ℤ) := rfl
/-- Value of `kingWeight` at `.bot`. -/
@[simp] theorem kingWeight_bot (p : Fin 3 → ℕ) : kingWeight p .bot = 1 := rfl
/-- Value of `kingWeight` on any interior arm vertex. -/
@[simp] theorem kingWeight_arm (p : Fin 3 → ℕ) (s : Fin 3) (i : Fin (p s - 1)) :
    kingWeight p (.arm s i) = 1 := rfl
/-- Value of `kingWeight` at any vertex other than `.top`. -/
theorem kingWeight_ne_top (p : Fin 3 → ℕ) {v : StarVertex p} (hv : v ≠ .top) :
    kingWeight p v = 1 := by cases v <;> first | exact absurd rfl hv | rfl
/-- The sum of `kingWeight p` over all vertices of the star quiver vanishes. -/
theorem sum_kingWeight_eq_zero (p : Fin 3 → ℕ) : ∑ v : StarVertex p, kingWeight p v = 0 := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (.top : StarVertex p)), kingWeight_top]
  have hsum : ∑ v ∈ Finset.univ.erase (.top : StarVertex p), kingWeight p v =
      ((Fintype.card (StarVertex p) - 1 : ℕ) : ℤ) := by
    rw [Finset.sum_congr rfl fun v hv ↦ kingWeight_ne_top p (Finset.ne_of_mem_erase hv),
      Finset.sum_const, nsmul_eq_mul, mul_one,
      Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
  rw [hsum, neg_add_cancel]
/-- Nonnegative integer multiples of `kingWeight p` are pairwise distinct. -/
theorem kingWeight_nsmul_injective (p : Fin 3 → ℕ) :
    Function.Injective (fun n : ℕ ↦ n • kingWeight p) := fun _ _ h ↦ by
  have hb := congrFun h .bot
  simp only [Pi.smul_apply, nsmul_eq_mul, kingWeight_bot, mul_one] at hb
  exact Int.ofNat.inj hb
/-- Underlying `StarVertex p` of a vertex of `DoubledStarQuiver p`. -/
def toStarVertex {p : Fin 3 → ℕ} (v : DoubledStarQuiver p) : StarVertex p := v
/-- King stability weight on `DoubledStarQuiver p` matching the sign convention of
`TauCeti.IsKingStable`. -/
def kingWeightDoubled (p : Fin 3 → ℕ) : DoubledStarQuiver p → ℤ :=
  fun v ↦ -kingWeight p (toStarVertex v)
/-- Pointwise value of `kingWeightDoubled`. -/
@[simp] theorem kingWeightDoubled_apply (p : Fin 3 → ℕ) (v : StarVertex p) :
    kingWeightDoubled p (Quiver.Symmetrify.of.obj v) = -kingWeight p v := rfl
private theorem finrank_vertex_eq_one {k : Type*} [Field k] {p : Fin 3 → ℕ}
    {M : TauCeti.QuiverRep k (DoubledStarQuiver p)} (hdim : TauCeti.dimVector M = fun _ ↦ 1)
    (v : DoubledStarQuiver p) : Module.finrank k (M.obj v) = 1 :=
  (TauCeti.dimVector_apply M v).symm.trans (congrFun hdim v)
private theorem submodule_eq_top_of_ne_bot_of_finrank_one {k V : Type*} [Field k]
    [AddCommGroup V] [Module k V] (h1 : Module.finrank k V = 1) {W : Submodule k V}
    (hW : W ≠ ⊥) : W = ⊤ := by
  have : FiniteDimensional k V := Module.finite_of_finrank_pos (h1 ▸ one_pos)
  have hpos : 0 < Module.finrank k W :=
    Nat.pos_of_ne_zero fun h0 ↦ hW (Submodule.finrank_eq_zero.mp h0)
  have hle : Module.finrank k W ≤ 1 := h1 ▸ Submodule.finrank_le W
  exact Submodule.eq_top_of_finrank_eq (by omega)
/-- Wemyss's stability criterion: a `(1, …, 1)`-dimensional representation `M` of
`DoubledStarQuiver p` over a field `k` is King `kingWeightDoubled p`-stable if and only if every
vertex admits a nonzero path from `.top`. -/
theorem isKingStable_iff_exists_nonzero_path_from_top {k : Type*} [Field k] {p : Fin 3 → ℕ}
    {M : TauCeti.QuiverRep k (DoubledStarQuiver p)} (hdim : TauCeti.dimVector M = fun _ ↦ 1) :
    TauCeti.IsKingStable (kingWeightDoubled p) M ↔
      ∀ v : StarVertex p, ∃ q : Quiver.Path (Quiver.Symmetrify.of.obj (.top : StarVertex p))
        (Quiver.Symmetrify.of.obj v),
          TauCeti.QuiverRep.mapₗ k (DoubledStarQuiver p) M q ≠ 0 := by
  let topV : DoubledStarQuiver p := Quiver.Symmetrify.of.obj (.top : StarVertex p)
  have hfin : ∀ v : DoubledStarQuiver p, Module.finrank k (M.obj v) = 1 :=
    finrank_vertex_eq_one hdim
  have hfin_le : ∀ (N : TauCeti.QuiverSubrep M) (v : DoubledStarQuiver p),
      Module.finrank k (N.toSubmodule v) ≤ 1 := fun N v ↦ by
    have : FiniteDimensional k (M.obj v) := Module.finite_of_finrank_pos (hfin v ▸ one_pos)
    exact (Submodule.finrank_le _).trans_eq (hfin v)
  have hpair_top :
      TauCeti.kingPairing (kingWeightDoubled p) (⊤ : TauCeti.QuiverSubrep M) = 0 := by
    rw [TauCeti.kingPairing_top]
    have hsum : ∑ v : DoubledStarQuiver p, kingWeightDoubled p v * (TauCeti.dimVector M v : ℤ) =
        -∑ v : StarVertex p, kingWeight p v := by
      simp only [hdim, Nat.cast_one, mul_one, kingWeightDoubled, Finset.sum_neg_distrib]; rfl
    rw [hsum, sum_kingWeight_eq_zero, neg_zero]
  have htot_pos : 0 < (⊤ : TauCeti.QuiverSubrep M).totalDim := by
    rw [TauCeti.QuiverSubrep.totalDim_top]
    exact Finset.sum_pos (fun v _ ↦ by rw [hdim]; exact one_pos) ⟨topV, Finset.mem_univ _⟩
  have hpair_erase : ∀ N : TauCeti.QuiverSubrep M,
      ∑ w ∈ Finset.univ.erase topV,
          kingWeightDoubled p w * (Module.finrank k (N.toSubmodule w) : ℤ) =
        -∑ w ∈ Finset.univ.erase topV, (Module.finrank k (N.toSubmodule w) : ℤ) := fun N ↦ by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun w hw ↦ ?_
    have hw' : toStarVertex w ≠ .top := Finset.ne_of_mem_erase hw
    rw [kingWeightDoubled, kingWeight_ne_top p hw', neg_one_mul]
  rw [TauCeti.isKingStable_iff]
  constructor
  · rintro ⟨_, _, hst⟩ v
    have : Nontrivial (M.obj topV) := Module.nontrivial_of_finrank_pos (hfin topV ▸ one_pos)
    obtain ⟨x, hx0⟩ := exists_ne (0 : M.obj topV)
    let N : TauCeti.QuiverSubrep M := TauCeti.QuiverSubrep.pathSpan (i := topV) x 0
    have hNtop_ne : N.toSubmodule topV ≠ ⊥ := fun hbot ↦
      hx0 ((Submodule.mem_bot k).mp (hbot ▸ TauCeti.QuiverSubrep.mem_pathSpan_zero (i := topV) x))
    have hNtop_eq := submodule_eq_top_of_ne_bot_of_finrank_one (hfin topV) hNtop_ne
    have hN_gt_bot : ⊥ < N := bot_lt_iff_ne_bot.mpr fun h ↦
      hNtop_ne (congrArg (fun S : TauCeti.QuiverSubrep M ↦ S.toSubmodule topV) h)
    have hN_eq_top : N = ⊤ := by
      by_contra hne
      have hneg := hst N hN_gt_bot (lt_top_iff_ne_top.mpr hne)
      obtain ⟨w₀, hw₀⟩ : ∃ w : DoubledStarQuiver p, N.toSubmodule w ≠ ⊤ := by
        by_contra h; push Not at h; exact hne (TauCeti.QuiverSubrep.ext h)
      have hw₀_ne : w₀ ≠ topV := fun heq ↦ hw₀ (heq ▸ hNtop_eq)
      have hw₀_bot : N.toSubmodule w₀ = ⊥ := by
        by_contra hb; exact hw₀ (submodule_eq_top_of_ne_bot_of_finrank_one (hfin w₀) hb)
      have hsum_lt :
          ∑ w ∈ Finset.univ.erase topV, (Module.finrank k (N.toSubmodule w) : ℤ) <
            ((Fintype.card (StarVertex p) - 1 : ℕ) : ℤ) := by
        have hcard : ((Fintype.card (StarVertex p) - 1 : ℕ) : ℤ) =
            ∑ _w ∈ Finset.univ.erase topV, (1 : ℤ) := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_one,
            Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]; rfl
        rw [hcard]
        refine Finset.sum_lt_sum (fun w _ ↦ Int.ofNat_le.mpr (hfin_le N w))
          ⟨w₀, Finset.mem_erase.mpr ⟨hw₀_ne, Finset.mem_univ _⟩,
            by rw [hw₀_bot, finrank_bot]; norm_num⟩
      have hkp : TauCeti.kingPairing (kingWeightDoubled p) N =
          ((Fintype.card (StarVertex p) - 1 : ℕ) : ℤ) -
            ∑ w ∈ Finset.univ.erase topV, (Module.finrank k (N.toSubmodule w) : ℤ) := by
        rw [TauCeti.kingPairing_def, ← Finset.add_sum_erase _ _ (Finset.mem_univ topV),
          hpair_erase N, hNtop_eq, finrank_top, hfin topV, Nat.cast_one, mul_one,
          kingWeightDoubled_apply, kingWeight_top, neg_neg, sub_eq_add_neg]
      omega
    have hv_top : N.toSubmodule (Quiver.Symmetrify.of.obj v) = ⊤ := by rw [hN_eq_top]; rfl
    by_contra hno; push Not at hno
    have hv_bot : N.toSubmodule (Quiver.Symmetrify.of.obj v) = ⊥ := by
      rw [TauCeti.QuiverSubrep.toSubmodule_pathSpan, Submodule.span_eq_bot]
      intro y hy; rw [TauCeti.QuiverSubrep.mem_pathImages] at hy
      obtain ⟨q, -, rfl⟩ := hy
      exact LinearMap.congr_fun (hno q)
        (x : TauCeti.QuiverRep.vertexSpace k (DoubledStarQuiver p) M topV)
    have htb : (⊤ : Submodule k (M.obj (Quiver.Symmetrify.of.obj v))) = ⊥ :=
      hv_top.symm.trans hv_bot
    have h01 : Module.finrank k (M.obj (Quiver.Symmetrify.of.obj v)) = 0 := by
      rw [← finrank_top k, htb, finrank_bot]
    exact one_ne_zero ((hfin _).symm.trans h01)
  · intro hpath
    refine ⟨htot_pos, hpair_top, fun N hbot htop ↦ ?_⟩
    have hNtop_bot : N.toSubmodule topV = ⊥ := by
      by_contra hne
      have hNtop_eq := submodule_eq_top_of_ne_bot_of_finrank_one (hfin topV) hne
      refine htop.ne (TauCeti.QuiverSubrep.ext fun w ↦ ?_)
      obtain ⟨q, hq⟩ := hpath w
      obtain ⟨z, hz⟩ : ∃ z : M.obj topV, M.map q z ≠ 0 := by
        by_contra h; push Not at h; exact hq (LinearMap.ext h)
      have hmem : M.map q z ∈ N.toSubmodule w := N.map_mem q (hNtop_eq.symm ▸ Submodule.mem_top)
      exact submodule_eq_top_of_ne_bot_of_finrank_one (hfin w) fun hb ↦
        hz ((Submodule.mem_bot k).mp (hb ▸ hmem))
    obtain ⟨w₀, hw₀⟩ : ∃ w₀ : DoubledStarQuiver p, N.toSubmodule w₀ ≠ ⊥ := by
      by_contra h; push Not at h; exact hbot.ne' (TauCeti.QuiverSubrep.ext h)
    have hw₀_ne : w₀ ≠ topV := fun heq ↦ hw₀ (heq ▸ hNtop_bot)
    have hw₀_top := submodule_eq_top_of_ne_bot_of_finrank_one (hfin w₀) hw₀
    rw [TauCeti.kingPairing_def, ← Finset.add_sum_erase _ _ (Finset.mem_univ topV),
      hNtop_bot, finrank_bot, Nat.cast_zero, mul_zero, zero_add, hpair_erase N, neg_lt_zero]
    refine Finset.sum_pos' (fun _ _ ↦ Int.natCast_nonneg _)
      ⟨w₀, Finset.mem_erase.mpr ⟨hw₀_ne, Finset.mem_univ _⟩, ?_⟩
    rw [hw₀_top, finrank_top, hfin w₀]; norm_num
end KingStability

/-! ### Semi-Invariant `ℕ`-Graded Algebra and GIT `Proj` Moduli Schemes -/

section SemiInvariantGrading
variable {k A : Type*} [CommSemiring k] [Semiring A] [Algebra k A] {p : Fin 3 → ℕ}
  (𝒜 : WeightMap p → Submodule k A)
/-- The semi-invariant subalgebra `⨁_{n : ℕ} 𝒜 (n • kingWeight p)` inside a `WeightMap p`-graded
algebra `A`. -/
def semiInvSubalgebra [GradedAlgebra 𝒜] : Subalgebra k A where
  carrier := (⨆ n : ℕ, 𝒜 (n • kingWeight p) : Submodule k A)
  mul_mem' {x y} hx hy := by
    refine Submodule.iSup_induction (fun n : ℕ ↦ 𝒜 (n • kingWeight p))
      (motive := fun b ↦ x * b ∈ ⨆ n : ℕ, 𝒜 (n • kingWeight p)) hy (fun n b hb ↦ ?_)
      (by simp) (fun _ _ h₁ h₂ ↦ by rw [mul_add]; exact Submodule.add_mem _ h₁ h₂)
    refine Submodule.iSup_induction (fun m : ℕ ↦ 𝒜 (m • kingWeight p))
      (motive := fun a ↦ a * b ∈ ⨆ n : ℕ, 𝒜 (n • kingWeight p)) hx (fun m a ha ↦ ?_)
      (by simp) (fun _ _ h₁ h₂ ↦ by rw [add_mul]; exact Submodule.add_mem _ h₁ h₂)
    exact Submodule.mem_iSup_of_mem (m + n) (by rw [add_smul]; exact SetLike.mul_mem_graded ha hb)
  one_mem' := Submodule.mem_iSup_of_mem 0 (by rw [zero_smul]; exact SetLike.one_mem_graded 𝒜)
  add_mem' := Submodule.add_mem _
  zero_mem' := Submodule.zero_mem _
  algebraMap_mem' r := Submodule.mem_iSup_of_mem 0 (by
    rw [zero_smul, Algebra.algebraMap_eq_smul_one]
    exact Submodule.smul_mem _ r (SetLike.one_mem_graded 𝒜))
/-- An element in `𝒜 (n • kingWeight p)` belongs to `semiInvSubalgebra 𝒜`. -/
theorem mem_semiInvSubalgebra_of_mem [GradedAlgebra 𝒜] {n : ℕ} {x : A}
    (hx : x ∈ 𝒜 (n • kingWeight p)) : x ∈ semiInvSubalgebra 𝒜 := Submodule.mem_iSup_of_mem n hx
/-- Degree-`n` graded piece of `semiInvSubalgebra 𝒜`, pulled back from `𝒜 (n • kingWeight p)`. -/
def semiInvGrading [GradedAlgebra 𝒜] : ℕ → Submodule k (semiInvSubalgebra 𝒜) :=
  fun n ↦ (𝒜 (n • kingWeight p)).comap (semiInvSubalgebra 𝒜).val.toLinearMap
/-- Definitional unfolding of `semiInvGrading`. -/
theorem semiInvGrading_def [GradedAlgebra 𝒜] (n : ℕ) :
    semiInvGrading 𝒜 n = (𝒜 (n • kingWeight p)).comap (semiInvSubalgebra 𝒜).val.toLinearMap := rfl
/-- Membership in `semiInvGrading 𝒜 n`. -/
@[simp] theorem mem_semiInvGrading_iff [GradedAlgebra 𝒜] {n : ℕ} {x : semiInvSubalgebra 𝒜} :
    x ∈ semiInvGrading 𝒜 n ↔ (x : A) ∈ 𝒜 (n • kingWeight p) := Iff.rfl
/-- Multiplicative grading structure on `semiInvGrading 𝒜`. -/
instance instGradedMonoidSemiInvGrading [GradedAlgebra 𝒜] :
    SetLike.GradedMonoid (semiInvGrading 𝒜) where
  one_mem := by
    rw [mem_semiInvGrading_iff, zero_smul, OneMemClass.coe_one]; exact SetLike.one_mem_graded 𝒜
  mul_mem _ _ _ _ hx hy := by
    rw [mem_semiInvGrading_iff, add_smul, MulMemClass.coe_mul]; exact SetLike.mul_mem_graded hx hy
/-- Internal direct sum decomposition of `semiInvSubalgebra 𝒜` into `semiInvGrading 𝒜`. -/
theorem isInternal_semiInvGrading [GradedAlgebra 𝒜] :
    DirectSum.IsInternal (semiInvGrading 𝒜) := by
  have hcomp : ∀ (x : DirectSum ℕ fun n ↦ semiInvGrading 𝒜 n) (m : ℕ),
      (DirectSum.decompose 𝒜 (DirectSum.coeAddMonoidHom (semiInvGrading 𝒜) x : A)
        (m • kingWeight p) : A) = (x m : A) := fun x m ↦ by
    induction x using DirectSum.induction_on with
    | zero => simp
    | of n a =>
      have ha : ((a : semiInvSubalgebra 𝒜) : A) ∈ 𝒜 (n • kingWeight p) := a.2
      rw [DirectSum.coeAddMonoidHom_of]
      by_cases hnm : n = m
      · subst hnm; rw [DirectSum.decompose_of_mem_same 𝒜 ha, DirectSum.of_eq_same]
      · rw [DirectSum.decompose_of_mem_ne 𝒜 ha (fun h ↦ hnm (kingWeight_nsmul_injective p h)),
          DirectSum.of_eq_of_ne _ _ _ (Ne.symm hnm), ZeroMemClass.coe_zero, ZeroMemClass.coe_zero]
    | add x y hx hy =>
      rw [map_add, Subalgebra.coe_add, DirectSum.decompose_add, DirectSum.add_apply,
        Submodule.coe_add, hx, hy]; rfl
  refine ⟨fun x y hxy ↦ DirectSum.ext fun m ↦ Subtype.ext (Subtype.ext ?_), fun y ↦ ?_⟩
  · rw [← hcomp x m, ← hcomp y m, hxy]
  · suffices h : ∃ hy' : (y : A) ∈ semiInvSubalgebra 𝒜,
        (⟨y.1, hy'⟩ : semiInvSubalgebra 𝒜) ∈
          LinearMap.range (DirectSum.coeLinearMap (semiInvGrading 𝒜)) by
      obtain ⟨_, hmem⟩ := h; exact hmem
    refine Submodule.iSup_induction (fun n : ℕ ↦ 𝒜 (n • kingWeight p))
      (motive := fun b ↦ ∃ hb : b ∈ semiInvSubalgebra 𝒜,
        (⟨b, hb⟩ : semiInvSubalgebra 𝒜) ∈
          LinearMap.range (DirectSum.coeLinearMap (semiInvGrading 𝒜))) y.2
      (fun n b hb ↦ ⟨mem_semiInvSubalgebra_of_mem 𝒜 hb,
        DirectSum.of (fun n ↦ semiInvGrading 𝒜 n) n ⟨⟨b, mem_semiInvSubalgebra_of_mem 𝒜 hb⟩, hb⟩,
        by simp⟩)
      ⟨zero_mem _, 0, by rw [map_zero]; rfl⟩
      (fun _ _ ⟨hb₁, x₁, hx₁⟩ ⟨hb₂, x₂, hx₂⟩ ↦
        ⟨add_mem hb₁ hb₂, x₁ + x₂, by rw [map_add, hx₁, hx₂]; rfl⟩)
/-- The `ℕ`-graded algebra structure on `semiInvSubalgebra 𝒜`. -/
noncomputable instance instGradedAlgebraSemiInvGrading [GradedAlgebra 𝒜] :
    GradedAlgebra (semiInvGrading 𝒜) :=
  DirectSum.IsInternal.gradedAlgebra (isInternal_semiInvGrading 𝒜)
/-- Canonical `k`-algebra isomorphism identifying `semiInvGrading 𝒜 0` with `𝒜 0`. -/
def semiInvGradingZeroEquiv [GradedAlgebra 𝒜] : ↥(semiInvGrading 𝒜 0) ≃ₐ[k] ↥(𝒜 0) where
  toFun x :=
    ⟨(x : semiInvSubalgebra 𝒜).1, by simpa only [mem_semiInvGrading_iff, zero_smul] using x.2⟩
  invFun y := ⟨⟨y.1, mem_semiInvSubalgebra_of_mem 𝒜 (n := 0) (by rw [zero_smul]; exact y.2)⟩,
    by rw [mem_semiInvGrading_iff, zero_smul]; exact y.2⟩
  left_inv _ := rfl; right_inv _ := rfl
  map_mul' _ _ := rfl; map_add' _ _ := rfl; commutes' _ := rfl
/-- Underlying value of `semiInvGradingZeroEquiv 𝒜 x`. -/
@[simp] theorem semiInvGradingZeroEquiv_apply_val [GradedAlgebra 𝒜]
    (x : ↥(semiInvGrading 𝒜 0)) : ((semiInvGradingZeroEquiv 𝒜 x : ↥(𝒜 0)) : A) = (x : A) := rfl
/-- Underlying value of `(semiInvGradingZeroEquiv 𝒜).symm y`. -/
@[simp] theorem semiInvGradingZeroEquiv_symm_apply_val [GradedAlgebra 𝒜] (y : ↥(𝒜 0)) :
    (((semiInvGradingZeroEquiv 𝒜).symm y : ↥(semiInvGrading 𝒜 0)) : A) = (y : A) := rfl
end SemiInvariantGrading

section ModuliSchemes
variable (k : Type*) [CommRing k]
/-- Membership criterion for `mathscrRGrading k p w`. -/
theorem mem_mathscrRGrading_iff {p : Fin 3 → ℕ} {w : WeightMap p} {x : mathscrR k p} :
    x ∈ mathscrRGrading k p w ↔
      ∃ f : repCoordRing k p, f.IsWeightedHomogeneous (arrowWeight p) w ∧ mathscrRMk k p f = x :=
  TauCeti.GradedAlgebra.mem_quotientPiece_iff _ _
/-- Image of a weighted homogeneous polynomial of weight `w` lies in `mathscrRGrading k p w`. -/
theorem mathscrRMk_mem_mathscrRGrading {p : Fin 3 → ℕ} {w : WeightMap p} {f : repCoordRing k p}
    (hf : f.IsWeightedHomogeneous (arrowWeight p) w) : mathscrRMk k p f ∈ mathscrRGrading k p w :=
  TauCeti.GradedAlgebra.mk_mem_quotientPiece _ _ hf
/-- Semi-invariant `k`-subalgebra of `mathscrR k p` along the `kingWeight p` ray. -/
noncomputable def reconSemiInvRing (p : Fin 3 → ℕ) (hp : ∀ i, 0 < p i) :
    Subalgebra k (mathscrR k p) :=
  let _ := gradedAlgebraMathscrR k p hp; semiInvSubalgebra (mathscrRGrading k p)
/-- `ℕ`-grading on `reconSemiInvRing k p hp`. -/
noncomputable def reconSemiInvGrading (p : Fin 3 → ℕ) (hp : ∀ i, 0 < p i) :
    ℕ → Submodule k (reconSemiInvRing k p hp) :=
  let _ := gradedAlgebraMathscrR k p hp; semiInvGrading (mathscrRGrading k p)
/-- `GradedAlgebra` instance for `reconSemiInvGrading k p hp`. -/
noncomputable instance instGradedAlgebraReconSemiInvGrading (p : Fin 3 → ℕ) (hp : ∀ i, 0 < p i) :
    GradedAlgebra (reconSemiInvGrading k p hp) :=
  let _ := gradedAlgebraMathscrR k p hp; instGradedAlgebraSemiInvGrading (mathscrRGrading k p)
/-- Membership in `reconSemiInvGrading k p hp n`. -/
@[simp] theorem mem_reconSemiInvGrading_iff {p : Fin 3 → ℕ} {hp : ∀ i, 0 < p i} {n : ℕ}
    {x : reconSemiInvRing k p hp} :
    x ∈ reconSemiInvGrading k p hp n ↔
      (x : mathscrR k p) ∈ mathscrRGrading k p (n • kingWeight p) := Iff.rfl
/-- Lift a polynomial of weight `n • kingWeight p` into `reconSemiInvRing k p hp`. -/
noncomputable def reconSemiInvMk {p : Fin 3 → ℕ} (hp : ∀ i, 0 < p i) {n : ℕ}
    {f : repCoordRing k p} (hf : f.IsWeightedHomogeneous (arrowWeight p) (n • kingWeight p)) :
    reconSemiInvRing k p hp :=
  let _ := gradedAlgebraMathscrR k p hp
  ⟨mathscrRMk k p f, mem_semiInvSubalgebra_of_mem (mathscrRGrading k p)
    (mathscrRMk_mem_mathscrRGrading k hf)⟩
/-- Underlying value of `reconSemiInvMk`. -/
@[simp] theorem reconSemiInvMk_val {p : Fin 3 → ℕ} (hp : ∀ i, 0 < p i) {n : ℕ}
    {f : repCoordRing k p} (hf : f.IsWeightedHomogeneous (arrowWeight p) (n • kingWeight p)) :
    (reconSemiInvMk k hp hf : mathscrR k p) = mathscrRMk k p f := rfl
/-- `reconSemiInvMk` lands in degree `n` of `reconSemiInvGrading`. -/
theorem reconSemiInvMk_mem {p : Fin 3 → ℕ} (hp : ∀ i, 0 < p i) {n : ℕ}
    {f : repCoordRing k p} (hf : f.IsWeightedHomogeneous (arrowWeight p) (n • kingWeight p)) :
    reconSemiInvMk k hp hf ∈ reconSemiInvGrading k p hp n := mathscrRMk_mem_mathscrRGrading k hf
/-- Degree-`0` equivalence `reconSemiInvGrading k p hp 0 ≃ₐ[k] mathscrRGrading k p 0`. -/
noncomputable def reconSemiInvGradingZeroEquiv (p : Fin 3 → ℕ) (hp : ∀ i, 0 < p i) :
    let _ := gradedAlgebraMathscrR k p hp
    ↥(reconSemiInvGrading k p hp 0) ≃ₐ[k] ↥(mathscrRGrading k p 0) :=
  let _ := gradedAlgebraMathscrR k p hp; semiInvGradingZeroEquiv (mathscrRGrading k p)
/-- Canonical quotient homomorphism `mathscrR k p →ₐ[k] deformedRepCoordRing k p hp γ`. -/
noncomputable def deformedRepMk (p : Fin 3 → ℕ) (hp : ∀ i, 0 < p i) (γ : DeformParams k p) :
    mathscrR k p →ₐ[k] deformedRepCoordRing k p hp γ :=
  Ideal.Quotient.mkₐ k (deformedRepIdeal k p hp γ)
/-- Membership criterion for `deformedRepGrading k p hp γ w`. -/
theorem mem_deformedRepGrading_iff {p : Fin 3 → ℕ} {hp : ∀ i, 0 < p i} {γ : DeformParams k p}
    {w : WeightMap p} {x : deformedRepCoordRing k p hp γ} :
    x ∈ deformedRepGrading k p hp γ w ↔
      ∃ y ∈ mathscrRGrading k p w, deformedRepMk k p hp γ y = x :=
  TauCeti.GradedAlgebra.mem_quotientPiece_iff _ _
/-- Semi-invariant `k`-subalgebra of `deformedRepCoordRing k p hp γ` along `kingWeight p`. -/
noncomputable def deformedSemiInvRing (p : Fin 3 → ℕ) (hp : ∀ i, 0 < p i) (γ : DeformParams k p) :
    Subalgebra k (deformedRepCoordRing k p hp γ) :=
  let _ := gradedAlgebraDeformedRep k p hp γ; semiInvSubalgebra (deformedRepGrading k p hp γ)
/-- `ℕ`-grading on `deformedSemiInvRing k p hp γ`. -/
noncomputable def deformedSemiInvGrading (p : Fin 3 → ℕ) (hp : ∀ i, 0 < p i)
    (γ : DeformParams k p) : ℕ → Submodule k (deformedSemiInvRing k p hp γ) :=
  let _ := gradedAlgebraDeformedRep k p hp γ; semiInvGrading (deformedRepGrading k p hp γ)
/-- `GradedAlgebra` instance for `deformedSemiInvGrading k p hp γ`. -/
noncomputable instance instGradedAlgebraDeformedSemiInvGrading (p : Fin 3 → ℕ) (hp : ∀ i, 0 < p i)
    (γ : DeformParams k p) : GradedAlgebra (deformedSemiInvGrading k p hp γ) :=
  let _ := gradedAlgebraDeformedRep k p hp γ
  instGradedAlgebraSemiInvGrading (deformedRepGrading k p hp γ)
/-- Membership in `deformedSemiInvGrading k p hp γ n`. -/
@[simp] theorem mem_deformedSemiInvGrading_iff {p : Fin 3 → ℕ} {hp : ∀ i, 0 < p i}
    {γ : DeformParams k p} {n : ℕ} {x : deformedSemiInvRing k p hp γ} :
    x ∈ deformedSemiInvGrading k p hp γ n ↔
      (x : deformedRepCoordRing k p hp γ) ∈ deformedRepGrading k p hp γ (n • kingWeight p) :=
  Iff.rfl
/-- Quotient `k`-algebra homomorphism from `reconSemiInvRing` to `deformedSemiInvRing`. -/
noncomputable def reconToDeformedSemiInvHom (p : Fin 3 → ℕ) (hp : ∀ i, 0 < p i)
    (γ : DeformParams k p) : reconSemiInvRing k p hp →ₐ[k] deformedSemiInvRing k p hp γ :=
  ((deformedRepMk k p hp γ).comp (reconSemiInvRing k p hp).val).codRestrict
    (deformedSemiInvRing k p hp γ) fun x ↦ by
      let _ := gradedAlgebraDeformedRep k p hp γ
      refine Submodule.iSup_induction (fun n : ℕ ↦ mathscrRGrading k p (n • kingWeight p))
        (motive := fun a ↦ deformedRepMk k p hp γ a ∈ deformedSemiInvRing k p hp γ) x.2
        (fun _ _ ha ↦ mem_semiInvSubalgebra_of_mem (deformedRepGrading k p hp γ)
          (TauCeti.GradedAlgebra.mk_mem_quotientPiece _ _ ha))
        (by rw [map_zero]; exact zero_mem _)
        (fun _ _ h₁ h₂ ↦ by rw [map_add]; exact add_mem h₁ h₂)
/-- Underlying value of `reconToDeformedSemiInvHom`. -/
@[simp] theorem reconToDeformedSemiInvHom_val (p : Fin 3 → ℕ) (hp : ∀ i, 0 < p i)
    (γ : DeformParams k p) (x : reconSemiInvRing k p hp) :
    (reconToDeformedSemiInvHom k p hp γ x : deformedRepCoordRing k p hp γ) =
      deformedRepMk k p hp γ (x : mathscrR k p) := rfl
/-- `reconToDeformedSemiInvHom` preserves the `ℕ`-grading. -/
theorem reconToDeformedSemiInvHom_mem_grading {p : Fin 3 → ℕ} {hp : ∀ i, 0 < p i}
    {γ : DeformParams k p} {n : ℕ} {x : reconSemiInvRing k p hp}
    (hx : x ∈ reconSemiInvGrading k p hp n) :
    reconToDeformedSemiInvHom k p hp γ x ∈ deformedSemiInvGrading k p hp γ n :=
  TauCeti.GradedAlgebra.mk_mem_quotientPiece _ _ hx
/-- Degree-`n` elements of `deformedSemiInvGrading` lift along `reconToDeformedSemiInvHom`. -/
theorem exists_reconToDeformedSemiInvHom_eq {p : Fin 3 → ℕ} {hp : ∀ i, 0 < p i}
    {γ : DeformParams k p} {n : ℕ} {g : deformedSemiInvRing k p hp γ}
    (hg : g ∈ deformedSemiInvGrading k p hp γ n) :
    ∃ f : reconSemiInvRing k p hp,
      f ∈ reconSemiInvGrading k p hp n ∧ reconToDeformedSemiInvHom k p hp γ f = g := by
  let _ := gradedAlgebraMathscrR k p hp
  obtain ⟨y, hy, hyEq⟩ := (mem_deformedRepGrading_iff k).mp hg
  exact ⟨⟨y, mem_semiInvSubalgebra_of_mem (mathscrRGrading k p) hy⟩, hy, Subtype.ext hyEq⟩
end ModuliSchemes

section ProjModuli
variable (k : Type u) [CommRing k]
/-- GIT `Proj` moduli scheme `ℳ_{ϑ₀}` for the quiver `Q` with relation `D₁ - D₂ + D₃ = 0`. -/
noncomputable abbrev moduliRecon (p : Fin 3 → ℕ) (hp : ∀ i, 0 < p i) :
    AlgebraicGeometry.Scheme.{u} := AlgebraicGeometry.Proj (reconSemiInvGrading k p hp)
/-- GIT `Proj` moduli scheme `ℳ_{ϑ₀}(Λ_γ, δ)` for the deformed reconstruction algebra `Λ_γ`. -/
noncomputable abbrev moduliDeformed (p : Fin 3 → ℕ) (hp : ∀ i, 0 < p i) (γ : DeformParams k p) :
    AlgebraicGeometry.Scheme.{u} := AlgebraicGeometry.Proj (deformedSemiInvGrading k p hp γ)
end ProjModuli

/-! ### Standard Spanning-Tree Charts `V^1_{i,j}, V^2_{i,j}, V^3_{i,j}` and Sections -/

section StandardCharts
/-- Index type for the standard open charts `V^1_{i,j}`, `V^2_{i,j}`, and `V^3_{i,j}`
(0-indexed: `chart1 i j` corresponds to `V^1_{i,j} = U^1_{i+1,j+1}`). -/
inductive ChartIndex (p : Fin 3 → ℕ) : Type
  | chart1 (i : Fin (p 1)) (j : Fin (p 2))
  | chart2 (i : Fin (p 0)) (j : Fin (p 2))
  | chart3 (i : Fin (p 0)) (j : Fin (p 1))
  deriving DecidableEq
/-- Finite-type instance on `ChartIndex p`. -/
instance instFintypeChartIndex (p : Fin 3 → ℕ) : Fintype (ChartIndex p) := Fintype.ofEquiv
  ((Fin (p 1) × Fin (p 2)) ⊕ (Fin (p 0) × Fin (p 2)) ⊕ (Fin (p 0) × Fin (p 1)))
  ⟨fun | .inl (i, j) => .chart1 i j | .inr (.inl (i, j)) => .chart2 i j
       | .inr (.inr (i, j)) => .chart3 i j,
   fun | .chart1 i j => .inl (i, j) | .chart2 i j => .inr (.inl (i, j))
       | .chart3 i j => .inr (.inr (i, j)),
   by rintro (⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩) <;> rfl, by rintro (⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩) <;> rfl⟩
/-- The arm whose full downward path `D_s` is nonvanishing on chart `c`. -/
def ChartIndex.mainArm {p : Fin 3 → ℕ} : ChartIndex p → Fin 3
  | .chart1 _ _ => 0 | .chart2 _ _ => 1 | .chart3 _ _ => 2
/-- Main arm of `ChartIndex.chart1` is arm `0`. -/
@[simp] theorem ChartIndex.mainArm_chart1 {p : Fin 3 → ℕ} (i : Fin (p 1)) (j : Fin (p 2)) :
    (ChartIndex.chart1 i j).mainArm = 0 := rfl
/-- Main arm of `ChartIndex.chart2` is arm `1`. -/
@[simp] theorem ChartIndex.mainArm_chart2 {p : Fin 3 → ℕ} (i : Fin (p 0)) (j : Fin (p 2)) :
    (ChartIndex.chart2 i j).mainArm = 1 := rfl
/-- Main arm of `ChartIndex.chart3` is arm `2`. -/
@[simp] theorem ChartIndex.mainArm_chart3 {p : Fin 3 → ℕ} (i : Fin (p 0)) (j : Fin (p 1)) :
    (ChartIndex.chart3 i j).mainArm = 2 := rfl
/-- Cut position on arm `s` for chart `c`: `p s` on `c.mainArm` and the cut index otherwise. -/
def ChartIndex.cutIdx {p : Fin 3 → ℕ} : ChartIndex p → Fin 3 → ℕ
  | .chart1 i j, s => if s = 0 then p 0 else if s = 1 then i.1 else j.1
  | .chart2 i j, s => if s = 0 then i.1 else if s = 1 then p 1 else j.1
  | .chart3 i j, s => if s = 0 then i.1 else if s = 1 then j.1 else p 2
/-- On its main arm, `c.cutIdx` equals the full arm length `p c.mainArm`. -/
@[simp] theorem ChartIndex.cutIdx_mainArm {p : Fin 3 → ℕ} (c : ChartIndex p) :
    c.cutIdx c.mainArm = p c.mainArm := by
  cases c <;> simp [ChartIndex.cutIdx, ChartIndex.mainArm]
/-- Away from `c.mainArm`, `c.cutIdx s` is strictly less than `p s`. -/
theorem ChartIndex.cutIdx_lt_of_ne_mainArm {p : Fin 3 → ℕ} (c : ChartIndex p) {s : Fin 3}
    (hs : s ≠ c.mainArm) : c.cutIdx s < p s := by
  cases c <;> fin_cases s <;> simp [ChartIndex.cutIdx, ChartIndex.mainArm] at hs ⊢
/-- `c.cutIdx s` never exceeds the arm length `p s`. -/
theorem ChartIndex.cutIdx_le {p : Fin 3 → ℕ} (c : ChartIndex p) (s : Fin 3) :
    c.cutIdx s ≤ p s := by
  by_cases hs : s = c.mainArm
  · rw [hs, ChartIndex.cutIdx_mainArm]
  · exact (c.cutIdx_lt_of_ne_mainArm hs).le
/-- The spanning-tree arrow set `T_c` of `DoubledArrow p` defining the chart `c`. -/
def chartTreeArrows (p : Fin 3 → ℕ) (c : ChartIndex p) : Set (DoubledArrow p) :=
  {e | match e with | .inl ⟨s, r⟩ => r.1 < c.cutIdx s | .inr ⟨s, r⟩ => c.cutIdx s < r.1}
/-- Characterization of membership in `chartTreeArrows p c`. -/
theorem chartTreeArrows_mem_iff (p : Fin 3 → ℕ) (c : ChartIndex p) (e : DoubledArrow p) :
    e ∈ chartTreeArrows p c ↔
      match e with | .inl ⟨s, r⟩ => r.1 < c.cutIdx s | .inr ⟨s, r⟩ => c.cutIdx s < r.1 := Iff.rfl
/-- Membership of a downward arrow in `chartTreeArrows p c`. -/
@[simp] theorem mem_chartTreeArrows_inl (p : Fin 3 → ℕ) (c : ChartIndex p) (s : Fin 3)
    (r : Fin (p s)) : (.inl ⟨s, r⟩ : DoubledArrow p) ∈ chartTreeArrows p c ↔ r.1 < c.cutIdx s :=
  Iff.rfl
/-- Membership of an upward arrow in `chartTreeArrows p c`. -/
@[simp] theorem mem_chartTreeArrows_inr (p : Fin 3 → ℕ) (c : ChartIndex p) (s : Fin 3)
    (r : Fin (p s)) : (.inr ⟨s, r⟩ : DoubledArrow p) ∈ chartTreeArrows p c ↔ c.cutIdx s < r.1 :=
  Iff.rfl
private theorem armVertex_eq (p : Fin 3 → ℕ) (s : Fin 3) (n : ℕ) :
    armVertex p s n =
      if h0 : n = 0 then .top
      else if h : n < p s then .arm s ⟨n - 1, by omega⟩
      else .bot := rfl
private theorem arrowSource_eq (p : Fin 3 → ℕ) (s : Fin 3) (r : Fin (p s)) :
    arrowSource p s r = if h : 0 < r.1 then .arm s ⟨r.1 - 1, by omega⟩ else .top := rfl
private theorem arrowTarget_eq (p : Fin 3 → ℕ) (s : Fin 3) (r : Fin (p s)) :
    arrowTarget p s r = if h : r.1 + 1 < p s then .arm s ⟨r.1, by omega⟩ else .bot := rfl
private theorem downPathDoubled_eq (p : Fin 3 → ℕ) (s : Fin 3) (hs : 0 < p s) :
    downPathDoubled p s hs =
      Quiver.Symmetrify.of.mapPath
        ((downSegPath p s (p s) le_rfl).cast rfl (armVertex_self p s hs)) := rfl
private theorem downPoly_eq (k : Type*) [CommRing k] (p : Fin 3 → ℕ) (s : Fin 3) :
    downPoly k p s = ∏ j : Fin (p s), dVar k s j := rfl
private theorem arrowWeight_eq (p : Fin 3 → ℕ) (e : DoubledArrow p) :
    arrowWeight p e =
      vertexWeight p (doubledArrowHead p e) - vertexWeight p (doubledArrowTail p e) := rfl
private theorem monomialWeight_eq (p : Fin 3 → ℕ) (d : DoubledArrow p →₀ ℕ) :
    monomialWeight p d = Finsupp.weight (R := ℕ) (arrowWeight p) d := rfl
/-- Interior vertex along arm `s` at step `m.1 + 1`. -/
theorem armVertex_arm (p : Fin 3 → ℕ) (s : Fin 3) (m : Fin (p s - 1)) :
    armVertex p s (m.1 + 1) = .arm s m := by
  rw [armVertex_eq]; simp [show m.1 + 1 < p s by omega]
/-- Upward path segment of length `m` along arm `s` starting at `.bot`. -/
def upStepsPath (p : Fin 3 → ℕ) (s : Fin 3) (hs : 0 < p s) :
    (m : ℕ) → m ≤ p s →
      Quiver.Path (Quiver.Symmetrify.of.obj (.bot : StarVertex p))
        (Quiver.Symmetrify.of.obj (armVertex p s (p s - m)))
  | 0, _ => Quiver.Path.nil.cast rfl (congrArg _ (by simp [hs]))
  | m + 1, hm =>
    (upStepsPath p s hs m (Nat.le_of_succ_le hm)).cons (Quiver.homOfEq
      (upHom p s ⟨p s - (m + 1), by omega⟩)
      (congrArg _ (by rw [arrowTarget_eq_armVertex]; congr 1; dsimp only; omega))
      (congrArg _ (by rw [arrowSource_eq_armVertex])))
/-- Upward path segment along arm `s` from `.bot` to `armVertex p s n`. -/
def upSegPathDoubled (p : Fin 3 → ℕ) (s : Fin 3) (hs : 0 < p s) (n : ℕ) (hn : n ≤ p s) :
    Quiver.Path (Quiver.Symmetrify.of.obj (.bot : StarVertex p))
      (Quiver.Symmetrify.of.obj (armVertex p s n)) :=
  (upStepsPath p s hs (p s - n) (Nat.sub_le _ _)).cast rfl
    (congrArg _ (by rw [Nat.sub_sub_self hn]))
/-- Unique directed spanning-tree path from `.top` to `v` in `DoubledStarQuiver p` using only
arrows in `chartTreeArrows p c`. -/
def chartTreePath (p : Fin 3 → ℕ) (hp : ∀ i, 0 < p i) (c : ChartIndex p) :
    (v : StarVertex p) →
      Quiver.Path (Quiver.Symmetrify.of.obj (.top : StarVertex p)) (Quiver.Symmetrify.of.obj v)
  | .top => .nil
  | .bot => downPathDoubled p c.mainArm (hp c.mainArm)
  | .arm s m =>
    if m.1 < c.cutIdx s then
      (Quiver.Symmetrify.of.mapPath (downSegPath p s (m.1 + 1) (by omega))).cast rfl
        (congrArg _ (armVertex_arm p s m))
    else
      ((downPathDoubled p c.mainArm (hp c.mainArm)).comp
        (upSegPathDoubled p s (hp s) (m.1 + 1) (by omega))).cast rfl
        (congrArg _ (armVertex_arm p s m))
private noncomputable def treePathExp {p : Fin 3 → ℕ} :
    ∀ {u v : DoubledStarQuiver p}, Quiver.Path u v → (DoubledArrow p →₀ ℕ)
  | _, _, .nil => 0
  | _, _, .cons q e => treePathExp q + Finsupp.single ((doubledArrowEquiv p).symm ⟨_, _, e⟩) 1
private theorem treePathExp_cast {p : Fin 3 → ℕ} {u v u' v' : DoubledStarQuiver p}
    (q : Quiver.Path u v) (hu : u = u') (hv : v = v') :
    treePathExp (q.cast hu hv) = treePathExp q := by
  subst hu; subst hv; rfl
private theorem treePathExp_comp {p : Fin 3 → ℕ} {u v w : DoubledStarQuiver p}
    (q₁ : Quiver.Path u v) (q₂ : Quiver.Path v w) :
    treePathExp (q₁.comp q₂) = treePathExp q₁ + treePathExp q₂ := by
  induction q₂ with
  | nil => simp [treePathExp]
  | cons _ _ ih => simp [Quiver.Path.comp_cons, treePathExp, ih, add_assoc]
private theorem doubledArrowEquiv_symm_homOfEq {p : Fin 3 → ℕ}
    {u v u' v' : DoubledStarQuiver p} (e : u ⟶ v) (hu : u = u') (hv : v = v') :
    (doubledArrowEquiv p).symm ⟨u', v', Quiver.homOfEq e hu hv⟩ =
      (doubledArrowEquiv p).symm ⟨u, v, e⟩ := by subst hu; subst hv; rfl
private theorem symmetrify_map_homOfEq {p : Fin 3 → ℕ} {u v u' v' : StarVertex p}
    (e : u ⟶ v) (hu : u = u') (hv : v = v') :
    Quiver.Symmetrify.of.map (Quiver.homOfEq e hu hv) =
      Quiver.homOfEq (Quiver.Symmetrify.of.map e) (congrArg _ hu) (congrArg _ hv) := by
  subst hu; subst hv; rfl
private theorem symmetrify_mapPath_cast {p : Fin 3 → ℕ} {u v u' v' : StarVertex p}
    (q : Quiver.Path u v) (hu : u = u') (hv : v = v') :
    Quiver.Symmetrify.of.mapPath (q.cast hu hv) =
      (Quiver.Symmetrify.of.mapPath q).cast (congrArg _ hu) (congrArg _ hv) := by
  subst hu; subst hv; rfl
private theorem arrowWeight_doubledArrowEquiv_symm {p : Fin 3 → ℕ}
    {u v : DoubledStarQuiver p} (e : u ⟶ v) :
    arrowWeight p ((doubledArrowEquiv p).symm ⟨u, v, e⟩) =
      vertexWeight p (toStarVertex v) - vertexWeight p (toStarVertex u) := by
  rcases e with ⟨a, h1, h2⟩ | ⟨a, h1, h2⟩
  · change vertexWeight p (arrowTarget p a.1 a.2) - vertexWeight p (arrowSource p a.1 a.2) = _
    rw [h1, h2]; rfl
  · change vertexWeight p (arrowSource p a.1 a.2) - vertexWeight p (arrowTarget p a.1 a.2) = _
    rw [h1, h2]; rfl
private theorem monomialWeight_treePathExp {p : Fin 3 → ℕ} {u v : DoubledStarQuiver p}
    (q : Quiver.Path u v) :
    monomialWeight p (treePathExp q) =
      vertexWeight p (toStarVertex v) - vertexWeight p (toStarVertex u) := by
  induction q with
  | nil => simp [treePathExp, monomialWeight_eq]
  | cons q e ih =>
    simp only [treePathExp, monomialWeight_eq, map_add, Finsupp.weight_single, one_smul]
    rw [← monomialWeight_eq, ih, arrowWeight_doubledArrowEquiv_symm]; abel
private theorem finset_sum_finsupp_apply {ι α : Type*} (s : Finset ι) (g : ι → α →₀ ℕ) (a : α) :
    (∑ i ∈ s, g i) a = ∑ i ∈ s, g i a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, Finsupp.add_apply, ih]
private theorem treePathExp_downSeg {p : Fin 3 → ℕ} {s : Fin 3} :
    ∀ (n : ℕ) (hn : n ≤ p s),
      treePathExp (Quiver.Symmetrify.of.mapPath (downSegPath p s n hn)) =
        ∑ r ∈ Finset.univ.filter (fun r : Fin (p s) ↦ r.1 < n),
          Finsupp.single (.inl ⟨s, r⟩) 1
  | 0, _ => by
    simp only [downSegPath, Prefunctor.mapPath, Nat.not_lt_zero, Finset.filter_false,
      Finset.sum_empty]
    change treePathExp (Quiver.Path.nil :
      Quiver.Path (Quiver.Symmetrify.of.obj (.top : StarVertex p))
        (Quiver.Symmetrify.of.obj .top)) = 0
    simp [treePathExp]
  | n + 1, hn => by
    rw [downSegPath, Prefunctor.mapPath, treePathExp, treePathExp_downSeg n (Nat.le_of_succ_le hn),
      symmetrify_map_homOfEq, doubledArrowEquiv_symm_homOfEq]
    have hset : Finset.univ.filter (fun r : Fin (p s) ↦ r.1 < n + 1) =
        insert (⟨n, hn⟩ : Fin (p s)) (Finset.univ.filter (fun r : Fin (p s) ↦ r.1 < n)) := by
      ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Fin.ext_iff]; omega
    rw [hset, Finset.sum_insert (by simp), add_comm]; rfl
private theorem treePathExp_upSteps {p : Fin 3 → ℕ} {s : Fin 3} (hs : 0 < p s) :
    ∀ (m : ℕ) (hm : m ≤ p s),
      treePathExp (upStepsPath p s hs m hm) =
        ∑ r ∈ Finset.univ.filter (fun r : Fin (p s) ↦ p s - m ≤ r.1),
          Finsupp.single (.inr ⟨s, r⟩) 1
  | 0, _ => by
    rw [upStepsPath, treePathExp_cast, treePathExp]
    symm; exact Finset.sum_eq_zero fun r hr ↦ by simp at hr; omega
  | m + 1, hm => by
    rw [upStepsPath, treePathExp, treePathExp_upSteps hs m (Nat.le_of_succ_le hm),
      doubledArrowEquiv_symm_homOfEq]
    have hset : Finset.univ.filter (fun r : Fin (p s) ↦ p s - (m + 1) ≤ r.1) =
        insert (⟨p s - (m + 1), by omega⟩ : Fin (p s))
          (Finset.univ.filter (fun r : Fin (p s) ↦ p s - m ≤ r.1)) := by
      ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Fin.ext_iff]; omega
    rw [hset, Finset.sum_insert (by simp; omega), add_comm]; rfl
private theorem prod_X_eq_monomial_sum (k : Type*) [CommRing k] {p : Fin 3 → ℕ} {ι : Type*}
    (s : Finset ι) (f : ι → DoubledArrow p) :
    (∏ i ∈ s, MvPolynomial.X (f i) : repCoordRing k p) =
      MvPolynomial.monomial (∑ i ∈ s, Finsupp.single (f i) 1) 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi, ih, MvPolynomial.X,
      MvPolynomial.monomial_mul_monomial, one_mul]
/-- Polynomial monomial obtained by multiplying coordinate variables along a path `q` in
`DoubledStarQuiver p`. -/
noncomputable def pathPoly (k : Type*) [CommRing k] {p : Fin 3 → ℕ} :
    ∀ {u v : DoubledStarQuiver p}, Quiver.Path u v → repCoordRing k p
  | _, _, .nil => 1
  | _, _, .cons q e => pathPoly k q * MvPolynomial.X ((doubledArrowEquiv p).symm ⟨_, _, e⟩)
private theorem pathPoly_eq_monomial (k : Type*) [CommRing k] {p : Fin 3 → ℕ}
    {u v : DoubledStarQuiver p} (q : Quiver.Path u v) :
    pathPoly k q = MvPolynomial.monomial (treePathExp q) 1 := by
  induction q with
  | nil => simp [pathPoly, treePathExp]
  | cons _ _ ih =>
    rw [pathPoly, treePathExp, ih, MvPolynomial.X, MvPolynomial.monomial_mul_monomial, one_mul]
private theorem pathPoly_downSeg (k : Type*) [CommRing k] (p : Fin 3 → ℕ) (s : Fin 3) (n : ℕ)
    (hn : n ≤ p s) :
    pathPoly k (Quiver.Symmetrify.of.mapPath (downSegPath p s n hn)) =
      ∏ r ∈ Finset.univ.filter (fun r : Fin (p s) ↦ r.1 < n), dVar k s r := by
  rw [pathPoly_eq_monomial, treePathExp_downSeg, ← prod_X_eq_monomial_sum]; rfl
private theorem pathPoly_downPathDoubled (k : Type*) [CommRing k] (p : Fin 3 → ℕ) (s : Fin 3)
    (hs : 0 < p s) : pathPoly k (downPathDoubled p s hs) = downPoly k p s := by
  rw [downPathDoubled_eq, symmetrify_mapPath_cast, pathPoly_eq_monomial, treePathExp_cast,
    ← pathPoly_eq_monomial, pathPoly_downSeg, downPoly_eq]
  simp
private theorem pathPoly_upSeg (k : Type*) [CommRing k] (p : Fin 3 → ℕ) (s : Fin 3)
    (hs : 0 < p s) (n : ℕ) (hn : n ≤ p s) :
    pathPoly k (upSegPathDoubled p s hs n hn) =
      ∏ r ∈ Finset.univ.filter (fun r : Fin (p s) ↦ n ≤ r.1), uVar k s r := by
  rw [upSegPathDoubled, pathPoly_eq_monomial, treePathExp_cast, treePathExp_upSteps,
    Nat.sub_sub_self hn, ← prod_X_eq_monomial_sum]; rfl

section VertexAndSectionPolys
variable (k : Type*) [CommRing k] (p : Fin 3 → ℕ) (hp : ∀ i, 0 < p i)
/-- Spanning-tree path monomial `P_{c, v}` from `.top` to `v` on chart `c`. -/
noncomputable def chartTreeVertexPoly (c : ChartIndex p) (v : StarVertex p) : repCoordRing k p :=
  pathPoly k (chartTreePath p hp c v)
/-- Definitional unfolding of `chartTreeVertexPoly`. -/
theorem chartTreeVertexPoly_def (c : ChartIndex p) (v : StarVertex p) :
    chartTreeVertexPoly k p hp c v = pathPoly k (chartTreePath p hp c v) := rfl
/-- At `.top`, the spanning-tree vertex monomial is `1`. -/
@[simp] theorem chartTreeVertexPoly_top (c : ChartIndex p) :
    chartTreeVertexPoly k p hp c .top = 1 := by
  rw [chartTreeVertexPoly_def, chartTreePath, pathPoly]
/-- At `.bot`, the spanning-tree vertex monomial is `downPoly k p c.mainArm`. -/
@[simp] theorem chartTreeVertexPoly_bot (c : ChartIndex p) :
    chartTreeVertexPoly k p hp c .bot = downPoly k p c.mainArm :=
  pathPoly_downPathDoubled k p c.mainArm (hp c.mainArm)
/-- At `.bot` on `chart1 i j`, the spanning-tree vertex monomial is `D₁`. -/
theorem chartTreeVertexPoly_bot_chart1 (i : Fin (p 1)) (j : Fin (p 2)) :
    chartTreeVertexPoly k p hp (.chart1 i j) .bot = downPoly k p 0 :=
  chartTreeVertexPoly_bot k p hp (.chart1 i j)
/-- At `.bot` on `chart2 i j`, the spanning-tree vertex monomial is `D₂`. -/
theorem chartTreeVertexPoly_bot_chart2 (i : Fin (p 0)) (j : Fin (p 2)) :
    chartTreeVertexPoly k p hp (.chart2 i j) .bot = downPoly k p 1 :=
  chartTreeVertexPoly_bot k p hp (.chart2 i j)
/-- At `.bot` on `chart3 i j`, the spanning-tree vertex monomial is `D₃`. -/
theorem chartTreeVertexPoly_bot_chart3 (i : Fin (p 0)) (j : Fin (p 1)) :
    chartTreeVertexPoly k p hp (.chart3 i j) .bot = downPoly k p 2 :=
  chartTreeVertexPoly_bot k p hp (.chart3 i j)
/-- Formula for `chartTreeVertexPoly` at an interior arm vertex above the cut. -/
theorem chartTreeVertexPoly_arm_of_lt (c : ChartIndex p) (s : Fin 3) (m : Fin (p s - 1))
    (hm : m.1 < c.cutIdx s) :
    chartTreeVertexPoly k p hp c (.arm s m) =
      ∏ r ∈ Finset.univ.filter (fun r : Fin (p s) ↦ r.1 ≤ m.1), dVar k s r := by
  rw [chartTreeVertexPoly_def, chartTreePath]
  simp only [hm, ↓reduceIte]
  rw [pathPoly_eq_monomial, treePathExp_cast, ← pathPoly_eq_monomial, pathPoly_downSeg]
  refine Finset.prod_congr ?_ fun _ _ ↦ rfl
  ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
/-- Formula for `chartTreeVertexPoly` at an interior arm vertex at or below the cut. -/
theorem chartTreeVertexPoly_arm_of_le (c : ChartIndex p) (s : Fin 3) (m : Fin (p s - 1))
    (hm : c.cutIdx s ≤ m.1) :
    chartTreeVertexPoly k p hp c (.arm s m) =
      downPoly k p c.mainArm *
        ∏ r ∈ Finset.univ.filter (fun r : Fin (p s) ↦ m.1 < r.1), uVar k s r := by
  rw [chartTreeVertexPoly_def, chartTreePath]
  simp only [show ¬ m.1 < c.cutIdx s by omega, ↓reduceIte]
  rw [pathPoly_eq_monomial, treePathExp_cast, treePathExp_comp, ← one_mul (1 : k),
    ← MvPolynomial.monomial_mul_monomial, ← pathPoly_eq_monomial, ← pathPoly_eq_monomial,
    pathPoly_downPathDoubled, pathPoly_upSeg]
  congr 1
/-- `chartTreeVertexPoly k p hp c v` is weighted homogeneous of weight `e_v - e_{top}`. -/
theorem chartTreeVertexPoly_isWeightedHomogeneous (c : ChartIndex p) (v : StarVertex p) :
    (chartTreeVertexPoly k p hp c v).IsWeightedHomogeneous (arrowWeight p)
      (vertexWeight p v - vertexWeight p .top) := by
  rw [chartTreeVertexPoly_def, pathPoly_eq_monomial]
  exact MvPolynomial.isWeightedHomogeneous_monomial _ _ _ (monomialWeight_treePathExp _)
private theorem chartTreeVertexPoly_armVertex_down (c : ChartIndex p) (s : Fin 3) {n : ℕ}
    (hn : n ≤ c.cutIdx s) :
    chartTreeVertexPoly k p hp c (armVertex p s n) =
      ∏ r ∈ Finset.univ.filter (fun r : Fin (p s) ↦ r.1 < n), dVar k s r := by
  have hle : n ≤ p s := hn.trans (c.cutIdx_le s)
  by_cases h0 : n = 0
  · subst h0; simp
  · by_cases hlt : n < p s
    · rw [show armVertex p s n = .arm s ⟨n - 1, by omega⟩ by rw [armVertex_eq]; simp [h0, hlt],
        chartTreeVertexPoly_arm_of_lt k p hp c s _ (by dsimp only; omega)]
      refine Finset.prod_congr ?_ fun _ _ ↦ rfl
      ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
    · have hnp : n = p s := by omega
      have hsm : s = c.mainArm := by
        by_contra hne; have := c.cutIdx_lt_of_ne_mainArm hne; omega
      subst hnp; rw [armVertex_self p s (hp s), chartTreeVertexPoly_bot, hsm, downPoly_eq]; simp
private theorem chartTreeVertexPoly_armVertex_up (c : ChartIndex p) (s : Fin 3) {n : ℕ}
    (hlo : c.cutIdx s < n) (hhi : n ≤ p s) :
    chartTreeVertexPoly k p hp c (armVertex p s n) =
      downPoly k p c.mainArm *
        ∏ r ∈ Finset.univ.filter (fun r : Fin (p s) ↦ n ≤ r.1), uVar k s r := by
  by_cases hlt : n < p s
  · rw [show armVertex p s n = .arm s ⟨n - 1, by omega⟩ by
        rw [armVertex_eq]; simp [show n ≠ 0 by omega, hlt],
      chartTreeVertexPoly_arm_of_le k p hp c s _ (by dsimp only; omega)]
    congr 1; refine Finset.prod_congr ?_ fun _ _ ↦ rfl
    ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
  · have hnp : n = p s := by omega
    subst hnp; rw [armVertex_self p s (hp s), chartTreeVertexPoly_bot]
    have hempty : Finset.univ.filter (fun r : Fin (p s) ↦ p s ≤ r.1) = ∅ := by
      ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
        iff_false]; omega
    rw [hempty, Finset.prod_empty, mul_one]
/-- Spanning-tree normalization recurrence: multiplying `chartTreeVertexPoly` at the tail of any
tree arrow `e ∈ chartTreeArrows p c` by `X e` yields `chartTreeVertexPoly` at the head of `e`. -/
theorem chartTreeVertexPoly_mul_treeArrow (c : ChartIndex p) {e : DoubledArrow p}
    (he : e ∈ chartTreeArrows p c) :
    chartTreeVertexPoly k p hp c (doubledArrowTail p e) * MvPolynomial.X e =
      chartTreeVertexPoly k p hp c (doubledArrowHead p e) := by
  rcases e with ⟨s, r⟩ | ⟨s, r⟩
  · rw [mem_chartTreeArrows_inl] at he
    change chartTreeVertexPoly k p hp c (arrowSource p s r) * dVar k s r =
      chartTreeVertexPoly k p hp c (arrowTarget p s r)
    rw [arrowSource_eq_armVertex, arrowTarget_eq_armVertex,
      chartTreeVertexPoly_armVertex_down k p hp c s (Nat.le_of_lt he),
      chartTreeVertexPoly_armVertex_down k p hp c s he]
    have hset : Finset.univ.filter (fun t : Fin (p s) ↦ t.1 < r.1 + 1) =
        insert r (Finset.univ.filter (fun t : Fin (p s) ↦ t.1 < r.1)) := by
      ext t; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Fin.ext_iff]; omega
    rw [hset, Finset.prod_insert (by simp), mul_comm]
  · rw [mem_chartTreeArrows_inr] at he
    change chartTreeVertexPoly k p hp c (arrowTarget p s r) * uVar k s r =
      chartTreeVertexPoly k p hp c (arrowSource p s r)
    rw [arrowTarget_eq_armVertex, arrowSource_eq_armVertex,
      chartTreeVertexPoly_armVertex_up k p hp c s (by omega) (by omega),
      chartTreeVertexPoly_armVertex_up k p hp c s he (Nat.le_of_lt r.isLt), mul_assoc]
    congr 1
    have hset : Finset.univ.filter (fun t : Fin (p s) ↦ r.1 ≤ t.1) =
        insert r (Finset.univ.filter (fun t : Fin (p s) ↦ r.1 + 1 ≤ t.1)) := by
      ext t; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Fin.ext_iff]; omega
    rw [hset, Finset.prod_insert (by simp), mul_comm]
/-- Standard chart section polynomial `s_c = ∏_{v ∈ Q₀} P_{c, v}` in `repCoordRing k p`. -/
noncomputable def chartSectionPoly (c : ChartIndex p) : repCoordRing k p :=
  ∏ v : StarVertex p, chartTreeVertexPoly k p hp c v
/-- Definitional unfolding of `chartSectionPoly`. -/
theorem chartSectionPoly_def (c : ChartIndex p) :
    chartSectionPoly k p hp c = ∏ v : StarVertex p, chartTreeVertexPoly k p hp c v := rfl
/-- Every vertex monomial `chartTreeVertexPoly k p hp c v` divides `chartSectionPoly k p hp c`. -/
theorem chartTreeVertexPoly_dvd_chartSectionPoly (c : ChartIndex p) (v : StarVertex p) :
    chartTreeVertexPoly k p hp c v ∣ chartSectionPoly k p hp c :=
  Finset.dvd_prod_of_mem _ (Finset.mem_univ v)
/-- Every spanning-tree arrow `e ∈ chartTreeArrows p c` divides `chartSectionPoly k p hp c`. -/
theorem X_dvd_chartSectionPoly_of_mem_chartTreeArrows (c : ChartIndex p) {e : DoubledArrow p}
    (he : e ∈ chartTreeArrows p c) : MvPolynomial.X e ∣ chartSectionPoly k p hp c :=
  dvd_trans ⟨chartTreeVertexPoly k p hp c (doubledArrowTail p e),
      by rw [mul_comm, chartTreeVertexPoly_mul_treeArrow k p hp c he]⟩
    (chartTreeVertexPoly_dvd_chartSectionPoly k p hp c (doubledArrowHead p e))
end VertexAndSectionPolys

private noncomputable def chartSectionExp (p : Fin 3 → ℕ) (hp : ∀ i, 0 < p i)
    (c : ChartIndex p) : DoubledArrow p →₀ ℕ :=
  ∑ v : StarVertex p, treePathExp (chartTreePath p hp c v)
private theorem chartSectionPoly_eq_monomial (k : Type*) [CommRing k] (p : Fin 3 → ℕ)
    (hp : ∀ i, 0 < p i) (c : ChartIndex p) :
    chartSectionPoly k p hp c = MvPolynomial.monomial (chartSectionExp p hp c) 1 := by
  rw [chartSectionPoly_def, chartSectionExp]
  have hprod : ∀ s : Finset (StarVertex p),
      ∏ v ∈ s, chartTreeVertexPoly k p hp c v =
        MvPolynomial.monomial (∑ v ∈ s, treePathExp (chartTreePath p hp c v)) 1 := fun s ↦ by
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, chartTreeVertexPoly_def,
        pathPoly_eq_monomial, MvPolynomial.monomial_mul_monomial, one_mul]
  exact hprod Finset.univ
private theorem sum_vertexWeight_sub_top (p : Fin 3 → ℕ) :
    ∑ v : StarVertex p, (vertexWeight p v - vertexWeight p .top) = kingWeight p := by
  funext u; rw [Finset.sum_apply]
  simp only [Pi.sub_apply, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul]
  have h1 : ∑ v : StarVertex p, vertexWeight p v u = 1 := by
    rw [Finset.sum_eq_single u (fun _ _ hne ↦ Pi.single_eq_of_ne' hne 1)
      (fun h ↦ absurd (Finset.mem_univ u) h)]
    exact Pi.single_eq_same u 1
  rw [h1]
  by_cases hu : u = .top
  · subst hu; rw [show vertexWeight p .top .top = 1 from Pi.single_eq_same _ _, mul_one,
      kingWeight_top]
    have hcard : 1 ≤ Fintype.card (StarVertex p) := Fintype.card_pos_iff.mpr ⟨.top⟩
    omega
  · rw [show vertexWeight p .top u = 0 from Pi.single_eq_of_ne hu 1, mul_zero, sub_zero,
      kingWeight_ne_top p hu]
private theorem monomialWeight_chartSectionExp (p : Fin 3 → ℕ) (hp : ∀ i, 0 < p i)
    (c : ChartIndex p) : monomialWeight p (chartSectionExp p hp c) = kingWeight p := by
  rw [chartSectionExp, monomialWeight_eq, map_sum]
  exact (Finset.sum_congr rfl fun _ _ ↦ monomialWeight_treePathExp _).trans
    (sum_vertexWeight_sub_top p)
/-- `chartSectionPoly k p hp c` is weighted homogeneous of weight `kingWeight p`. -/
theorem chartSectionPoly_isWeightedHomogeneous (k : Type*) [CommRing k] (p : Fin 3 → ℕ)
    (hp : ∀ i, 0 < p i) (c : ChartIndex p) :
    (chartSectionPoly k p hp c).IsWeightedHomogeneous (arrowWeight p) (kingWeight p) := by
  rw [chartSectionPoly_eq_monomial]
  exact MvPolynomial.isWeightedHomogeneous_monomial _ _ _ (monomialWeight_chartSectionExp p hp c)
private theorem sum_single_pos_mem {ι α : Type*} {s : Finset ι} {f : ι → α}
    {a : α} (h : 0 < (∑ i ∈ s, (Finsupp.single (f i) 1 : α →₀ ℕ)) a) : ∃ i ∈ s, f i = a := by
  classical
  rw [finset_sum_finsupp_apply] at h
  by_contra hno; push Not at hno
  have h0 : ∑ i ∈ s, (Finsupp.single (f i) 1 : α →₀ ℕ) a = 0 :=
    Finset.sum_eq_zero fun i hi ↦ Finsupp.single_eq_of_ne (Ne.symm (hno i hi))
  omega
private theorem treePathExp_chartTreePath_mem {p : Fin 3 → ℕ} (hp : ∀ i, 0 < p i) (c : ChartIndex p)
    (v : StarVertex p) {e : DoubledArrow p} (he : 0 < treePathExp (chartTreePath p hp c v) e) :
    e ∈ chartTreeArrows p c := by
  have hmain : ∀ {e' : DoubledArrow p},
      0 < treePathExp (downPathDoubled p c.mainArm (hp c.mainArm)) e' →
      e' ∈ chartTreeArrows p c := fun h' ↦ by
    rw [downPathDoubled_eq, symmetrify_mapPath_cast, treePathExp_cast, treePathExp_downSeg] at h'
    obtain ⟨r, hr, rfl⟩ := sum_single_pos_mem h'
    rw [mem_chartTreeArrows_inl, ChartIndex.cutIdx_mainArm]; exact (Finset.mem_filter.mp hr).2
  cases v with
  | top => simp [chartTreePath, treePathExp] at he
  | bot => exact hmain he
  | arm s m =>
    rw [chartTreePath] at he
    split_ifs at he with hm
    · rw [treePathExp_cast, treePathExp_downSeg] at he
      obtain ⟨r, hr, rfl⟩ := sum_single_pos_mem he
      have hr' := (Finset.mem_filter.mp hr).2; rw [mem_chartTreeArrows_inl]; omega
    · rw [treePathExp_cast, treePathExp_comp, Finsupp.add_apply] at he
      by_cases h1 : 0 < treePathExp (downPathDoubled p c.mainArm (hp c.mainArm)) e
      · exact hmain h1
      · have h2 : 0 < treePathExp (upSegPathDoubled p s (hp s) (m.1 + 1) (by omega)) e := by omega
        rw [upSegPathDoubled, treePathExp_cast, treePathExp_upSteps,
          Nat.sub_sub_self (by omega)] at h2
        obtain ⟨r, hr, rfl⟩ := sum_single_pos_mem h2
        have hr' := (Finset.mem_filter.mp hr).2; rw [mem_chartTreeArrows_inr]; omega
private theorem chartSectionExp_mem_chartTreeArrows {p : Fin 3 → ℕ} (hp : ∀ i, 0 < p i)
    (c : ChartIndex p) {e : DoubledArrow p} (he : 0 < chartSectionExp p hp c e) :
    e ∈ chartTreeArrows p c := by
  rw [chartSectionExp, finset_sum_finsupp_apply] at he
  by_contra hnot
  have h0 : ∑ v : StarVertex p, treePathExp (chartTreePath p hp c v) e = 0 :=
    Finset.sum_eq_zero fun v _ ↦ Nat.eq_zero_of_not_pos fun hp' ↦
      hnot (treePathExp_chartTreePath_mem hp c v hp')
  omega

section ChartSectionsAndOpens
variable (k : Type*) [CommRing k] (p : Fin 3 → ℕ) (hp : ∀ i, 0 < p i)
/-- Degree-`1` homogeneous chart section `s_c` in `reconSemiInvRing k p hp`. -/
noncomputable def chartSectionRecon (c : ChartIndex p) : reconSemiInvRing k p hp :=
  reconSemiInvMk k hp (n := 1) (f := chartSectionPoly k p hp c)
    (by simpa only [one_smul] using chartSectionPoly_isWeightedHomogeneous k p hp c)
/-- Underlying value of `chartSectionRecon`. -/
@[simp] theorem chartSectionRecon_val (c : ChartIndex p) :
    (chartSectionRecon k p hp c : mathscrR k p) =
      mathscrRMk k p (chartSectionPoly k p hp c) := rfl
/-- `chartSectionRecon k p hp c` is homogeneous of degree `1` in `reconSemiInvGrading`. -/
theorem chartSectionRecon_mem_one (c : ChartIndex p) :
    chartSectionRecon k p hp c ∈ reconSemiInvGrading k p hp 1 := reconSemiInvMk_mem k hp _
/-- Degree-`1` homogeneous chart section `s_c` in `deformedSemiInvRing k p hp γ`. -/
noncomputable def chartSectionDeformed (γ : DeformParams k p) (c : ChartIndex p) :
    deformedSemiInvRing k p hp γ :=
  reconToDeformedSemiInvHom k p hp γ (chartSectionRecon k p hp c)
/-- Underlying value of `chartSectionDeformed`. -/
@[simp] theorem chartSectionDeformed_val (γ : DeformParams k p) (c : ChartIndex p) :
    (chartSectionDeformed k p hp γ c : deformedRepCoordRing k p hp γ) =
      deformedRepMk k p hp γ (mathscrRMk k p (chartSectionPoly k p hp c)) := rfl
/-- `chartSectionDeformed k p hp γ c` is homogeneous of degree `1` in `deformedSemiInvGrading`. -/
theorem chartSectionDeformed_mem_one (γ : DeformParams k p) (c : ChartIndex p) :
    chartSectionDeformed k p hp γ c ∈ deformedSemiInvGrading k p hp γ 1 :=
  reconToDeformedSemiInvHom_mem_grading k (chartSectionRecon_mem_one k p hp c)
end ChartSectionsAndOpens

section ChartOpens
variable (k : Type u) [CommRing k] (p : Fin 3 → ℕ) (hp : ∀ i, 0 < p i)
/-- Standard basic open chart `V_c = D₊(s_c)` inside `moduliRecon k p hp`. -/
noncomputable def chartOpenRecon (c : ChartIndex p) : (moduliRecon k p hp).Opens :=
  AlgebraicGeometry.Proj.basicOpen (reconSemiInvGrading k p hp) (chartSectionRecon k p hp c)
/-- Definitional unfolding of `chartOpenRecon`. -/
theorem chartOpenRecon_def (c : ChartIndex p) :
    chartOpenRecon k p hp c =
      AlgebraicGeometry.Proj.basicOpen (reconSemiInvGrading k p hp)
        (chartSectionRecon k p hp c) :=
  rfl
/-- Standard basic open chart `V_c = D₊(s_c)` inside `moduliDeformed k p hp γ`. -/
noncomputable def chartOpenDeformed (γ : DeformParams k p) (c : ChartIndex p) :
    (moduliDeformed k p hp γ).Opens :=
  AlgebraicGeometry.Proj.basicOpen (deformedSemiInvGrading k p hp γ)
    (chartSectionDeformed k p hp γ c)
/-- Definitional unfolding of `chartOpenDeformed`. -/
theorem chartOpenDeformed_def (γ : DeformParams k p) (c : ChartIndex p) :
    chartOpenDeformed k p hp γ c =
      AlgebraicGeometry.Proj.basicOpen (deformedSemiInvGrading k p hp γ)
        (chartSectionDeformed k p hp γ c) := rfl
end ChartOpens
end StandardCharts

/-! ### Covering Theorems (`\label{Cover}` and `\label{modulicoverDeformed}`) -/

section Covering
/-- Directed reachability in `DoubledStarQuiver p` using only arrows from a subset `S`. -/
inductive ArrowReach (p : Fin 3 → ℕ) (S : Set (DoubledArrow p)) (u : StarVertex p) :
    StarVertex p → Prop
  | refl : ArrowReach p S u u
  | step {v w : StarVertex p} (e : DoubledArrow p) (he : e ∈ S)
      (ht : doubledArrowTail p e = v) (hh : doubledArrowHead p e = w)
      (h : ArrowReach p S u v) : ArrowReach p S u w
/-- Monotonicity of `ArrowReach` under enlargement of the arrow subset. -/
theorem ArrowReach.mono {p : Fin 3 → ℕ} {S T : Set (DoubledArrow p)} (hST : S ⊆ T)
    {u v : StarVertex p} (h : ArrowReach p S u v) : ArrowReach p T u v := by
  induction h with
  | refl => exact .refl
  | step e he ht hh _ ih => exact .step e (hST he) ht hh ih
private theorem ArrowReach.mem_of_closed {p : Fin 3 → ℕ} {S : Set (DoubledArrow p)}
    {A : Set (StarVertex p)} {u v : StarVertex p} (hu : u ∈ A)
    (hclosed : ∀ e ∈ S, doubledArrowTail p e ∈ A → doubledArrowHead p e ∈ A)
    (hreach : ArrowReach p S u v) : v ∈ A := by
  induction hreach with
  | refl => exact hu
  | step e he ht hh _ ih => exact hh ▸ hclosed e he (ht.symm ▸ ih)
/-- Combinatorial covering lemma: if every vertex of `StarVertex p` is reachable from `.top`
using arrows in `S`, then `S` contains the spanning tree `chartTreeArrows p c` of some standard
chart `c : ChartIndex p`. -/
theorem exists_chartIndex_of_reachable {p : Fin 3 → ℕ} (hp : ∀ i, 0 < p i)
    {S : Set (DoubledArrow p)} (hreach : ∀ v : StarVertex p, ArrowReach p S .top v) :
    ∃ c : ChartIndex p, chartTreeArrows p c ⊆ S := by
  classical
  have hfull : ∃ k : Fin 3, ∀ r : Fin (p k), (.inl ⟨k, r⟩ : DoubledArrow p) ∈ S := by
    by_contra hnone; push Not at hnone
    choose rmiss hrmiss using hnone
    let A : Set (StarVertex p) := {v | match v with
      | .top => True | .bot => False | .arm s m => m.1 < (rmiss s).1}
    have hclosed : ∀ e ∈ S, doubledArrowTail p e ∈ A → doubledArrowHead p e ∈ A := by
      rintro (⟨s, r⟩ | ⟨s, r⟩) he ht
      · have hrle : r.1 ≤ (rmiss s).1 := by
          change arrowSource p s r ∈ A at ht; rw [arrowSource_eq] at ht
          split_ifs at ht with h0
          · change r.1 - 1 < (rmiss s).1 at ht; omega
          · omega
        have hrne : r ≠ rmiss s := fun h ↦ hrmiss s (h ▸ he)
        have hrlt : r.1 < (rmiss s).1 := lt_of_le_of_ne hrle fun h ↦ hrne (Fin.ext h)
        have hltp : r.1 + 1 < p s := lt_of_le_of_lt hrlt (rmiss s).isLt
        change arrowTarget p s r ∈ A; rw [arrowTarget_eq]; simp only [hltp, ↓reduceDIte]
        exact hrlt
      · change arrowTarget p s r ∈ A at ht; rw [arrowTarget_eq] at ht
        split_ifs at ht with hltp
        · change r.1 < (rmiss s).1 at ht
          change arrowSource p s r ∈ A; rw [arrowSource_eq]
          split_ifs with h0
          · change r.1 - 1 < (rmiss s).1; omega
          · trivial
        · exact ht.elim
    exact ArrowReach.mem_of_closed (A := A) (by trivial : StarVertex.top ∈ A) hclosed
      (hreach .bot)
  have hcut : ∀ s : Fin 3, ∃ cut : Fin (p s),
      (∀ r : Fin (p s), r.1 < cut.1 → (.inl ⟨s, r⟩ : DoubledArrow p) ∈ S) ∧
        (∀ r : Fin (p s), cut.1 < r.1 → (.inr ⟨s, r⟩ : DoubledArrow p) ∈ S) := fun s ↦ by
    let miss := Finset.univ.filter (fun r : Fin (p s) ↦ (.inl ⟨s, r⟩ : DoubledArrow p) ∉ S)
    by_cases hne : miss.Nonempty
    · refine ⟨miss.min' hne, fun r hr ↦ ?_, fun r hr ↦ ?_⟩
      · by_contra hnot
        exact not_lt_of_ge
          (Finset.min'_le miss r (Finset.mem_filter.mpr ⟨Finset.mem_univ r, hnot⟩)) hr
      · by_contra hup
        let cut := miss.min' hne
        have hcut_miss : (.inl ⟨s, cut⟩ : DoubledArrow p) ∉ S :=
          (Finset.mem_filter.mp (Finset.min'_mem miss hne)).2
        let A : Set (StarVertex p) := {v | match v with
          | .arm t m => ¬ (t = s ∧ cut.1 ≤ m.1 ∧ m.1 < r.1) | _ => True}
        have hclosed : ∀ e ∈ S, doubledArrowTail p e ∈ A → doubledArrowHead p e ∈ A := by
          rintro (⟨t, q⟩ | ⟨t, q⟩) he ht
          · change arrowTarget p t q ∈ A; rw [arrowTarget_eq]
            split_ifs with hlt
            · rintro ⟨rfl, h1, h2⟩; dsimp only at h1 h2
              by_cases hqc : q.1 = cut.1
              · exact hcut_miss ((Fin.ext hqc) ▸ he)
              · change arrowSource p t q ∈ A at ht; rw [arrowSource_eq] at ht
                simp only [show 0 < q.1 by omega, ↓reduceDIte] at ht
                exact ht ⟨rfl, by dsimp only; omega, by dsimp only; omega⟩
            · trivial
          · change arrowSource p t q ∈ A; rw [arrowSource_eq]
            split_ifs with h0
            · rintro ⟨rfl, h1, h2⟩; dsimp only at h1 h2
              by_cases hqr : q.1 = r.1
              · exact hup ((Fin.ext hqr) ▸ he)
              · change arrowTarget p t q ∈ A at ht; rw [arrowTarget_eq] at ht
                simp only [show q.1 + 1 < p t by omega, ↓reduceDIte] at ht
                exact ht ⟨rfl, by dsimp only; omega, by dsimp only; omega⟩
            · trivial
        exact ArrowReach.mem_of_closed (A := A) (by trivial : StarVertex.top ∈ A) hclosed
          (hreach (.arm s ⟨cut.1, by omega⟩)) ⟨rfl, le_rfl, hr⟩
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      refine ⟨⟨p s - 1, Nat.sub_lt (hp s) one_pos⟩, fun r _ ↦ ?_,
        fun r hr ↦ by dsimp only at hr; omega⟩
      by_contra hnot
      have hmem : r ∈ miss := Finset.mem_filter.mpr ⟨Finset.mem_univ r, hnot⟩
      rw [hne] at hmem; exact Finset.notMem_empty r hmem
  obtain ⟨k, hk⟩ := hfull
  choose cut hcut_d hcut_u using hcut
  have hsub : ∀ (c : ChartIndex p),
      (∀ r : Fin (p c.mainArm), (.inl ⟨c.mainArm, r⟩ : DoubledArrow p) ∈ S) →
      (∀ s ≠ c.mainArm, c.cutIdx s = (cut s).1) → chartTreeArrows p c ⊆ S := by
    intro c hmain hc; rintro (⟨s, r⟩ | ⟨s, r⟩) he
    · by_cases hs : s = c.mainArm
      · subst hs; exact hmain r
      · rw [mem_chartTreeArrows_inl, hc s hs] at he; exact hcut_d s r he
    · by_cases hs : s = c.mainArm
      · subst hs; rw [mem_chartTreeArrows_inr, ChartIndex.cutIdx_mainArm] at he; omega
      · rw [mem_chartTreeArrows_inr, hc s hs] at he; exact hcut_u s r he
  fin_cases k
  · exact ⟨.chart1 (cut 1) (cut 2), hsub _ hk fun s hs ↦ by
      fin_cases s <;> first | exact absurd rfl hs | rfl⟩
  · exact ⟨.chart2 (cut 0) (cut 2), hsub _ hk fun s hs ↦ by
      fin_cases s <;> first | exact absurd rfl hs | rfl⟩
  · exact ⟨.chart3 (cut 0) (cut 1), hsub _ hk fun s hs ↦ by
      fin_cases s <;> first | exact absurd rfl hs | rfl⟩
/-- Weight-reachability lemma: if a monomial exponent `d` has character weight `n • kingWeight p`
with `0 < n`, then every vertex of `StarVertex p` is reachable from `.top` using only arrows
occurring with positive exponent in `d`. -/
theorem reachable_of_monomialWeight_eq_nsmul_kingWeight {p : Fin 3 → ℕ}
    {d : DoubledArrow p →₀ ℕ} {n : ℕ} (hn : 0 < n)
    (hd : monomialWeight p d = n • kingWeight p) (v : StarVertex p) :
    ArrowReach p {e | 0 < d e} .top v := by
  classical
  let S : Set (DoubledArrow p) := {e | 0 < d e}
  let U : Finset (StarVertex p) := Finset.univ.filter fun u ↦ ¬ ArrowReach p S .top u
  by_contra hnot
  have hvU : v ∈ U := Finset.mem_filter.mpr ⟨Finset.mem_univ v, hnot⟩
  have hpos : 0 < ∑ u ∈ U, monomialWeight p d u := by
    have hsum : ∑ u ∈ U, monomialWeight p d u = (U.card : ℤ) * (n : ℤ) := by
      have hterm : ∀ u ∈ U, monomialWeight p d u = (n : ℤ) := fun u hu ↦ by
        have hne : u ≠ .top := fun h ↦ (Finset.mem_filter.mp hu).2 (h ▸ ArrowReach.refl)
        rw [hd, Pi.smul_apply, nsmul_eq_mul, kingWeight_ne_top p hne, mul_one]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
    rw [hsum]
    exact mul_pos (Int.natCast_pos.mpr (Finset.card_pos.mpr ⟨v, hvU⟩)) (Int.natCast_pos.mpr hn)
  have hnonpos : ∑ u ∈ U, monomialWeight p d u ≤ 0 := by
    have hexpand : ∑ u ∈ U, monomialWeight p d u =
        ∑ e ∈ d.support, (d e : ℤ) * ∑ u ∈ U, arrowWeight p e u := by
      have hpt : ∀ u : StarVertex p, monomialWeight p d u =
          ∑ e ∈ d.support, (d e : ℤ) * arrowWeight p e u := fun u ↦ by
        simp only [monomialWeight_eq, Finsupp.weight_apply, Finsupp.sum, Finset.sum_apply]
        simp only [Pi.smul_apply, nsmul_eq_mul]
      simp_rw [hpt, Finset.mul_sum]; exact Finset.sum_comm
    rw [hexpand]
    refine Finset.sum_nonpos fun e he ↦ mul_nonpos_of_nonneg_of_nonpos (Int.natCast_nonneg _) ?_
    have heS : e ∈ S := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp he)
    have hvw : ∀ w : StarVertex p, ∑ u ∈ U, vertexWeight p w u = if w ∈ U then 1 else 0 :=
      fun w ↦ by
        by_cases hw : w ∈ U
        · simp only [hw, ↓reduceIte]
          rw [Finset.sum_eq_single w (fun _ _ hne ↦ Pi.single_eq_of_ne hne 1)
            (fun h ↦ absurd hw h)]
          exact Pi.single_eq_same w 1
        · simp only [hw, ↓reduceIte]
          exact Finset.sum_eq_zero fun u hu ↦ Pi.single_eq_of_ne (by rintro rfl; exact hw hu) 1
    simp only [arrowWeight_eq, Pi.sub_apply, Finset.sum_sub_distrib, hvw]
    by_cases htail : doubledArrowTail p e ∈ U
    · split_ifs <;> omega
    · have hrtail : ArrowReach p S .top (doubledArrowTail p e) := by
        by_contra hnr; exact htail (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnr⟩)
      have hhead : doubledArrowHead p e ∉ U := fun hh ↦
        (Finset.mem_filter.mp hh).2 (ArrowReach.step e heS rfl rfl hrtail)
      simp [htail, hhead]
  omega
/-- Every positive-degree homogeneous element of `reconSemiInvRing k p hp` lies in the radical of
the ideal generated by the standard chart sections `chartSectionRecon k p hp c`. -/
theorem exists_pow_mem_span_chartSections_recon (k : Type*) [CommRing k] (p : Fin 3 → ℕ)
    (hp : ∀ i, 0 < p i) {n : ℕ} (hn : 0 < n) {f : reconSemiInvRing k p hp}
    (hf : f ∈ reconSemiInvGrading k p hp n) :
    f ∈ (Ideal.span (Set.range (chartSectionRecon k p hp))).radical := by
  classical
  obtain ⟨P, hP, hPeq⟩ := (mem_mathscrRGrading_iff k).mp hf
  have hmono : ∀ d ∈ P.support,
      ∃ (hf' : (MvPolynomial.monomial d (P.coeff d)).IsWeightedHomogeneous (arrowWeight p)
        (n • kingWeight p)),
        reconSemiInvMk k hp hf' ∈
          (Ideal.span (Set.range (chartSectionRecon k p hp))).radical := fun d hd ↦ by
    have hwd : monomialWeight p d = n • kingWeight p := hP (MvPolynomial.mem_support_iff.mp hd)
    have hhom := MvPolynomial.isWeightedHomogeneous_monomial (arrowWeight p) d (P.coeff d) hwd
    refine ⟨hhom, ?_⟩
    obtain ⟨c, hc⟩ := exists_chartIndex_of_reachable hp
      (reachable_of_monomialWeight_eq_nsmul_kingWeight hn hwd)
    let M : ℕ := (chartSectionExp p hp c).support.sup (chartSectionExp p hp c) + 1
    have hle : chartSectionExp p hp c ≤ M • d := fun e ↦ by
      by_cases he : 0 < chartSectionExp p hp c e
      · have hde : 1 ≤ d e := hc (chartSectionExp_mem_chartTreeArrows hp c he)
        have hsup := Finset.le_sup (f := chartSectionExp p hp c)
          (Finsupp.mem_support_iff.mpr (Nat.ne_of_gt he))
        calc chartSectionExp p hp c e ≤ M := Nat.le_succ_of_le hsup
          _ = M * 1 := (mul_one M).symm
          _ ≤ M * d e := Nat.mul_le_mul_left M hde
      · simp [Nat.eq_zero_of_not_pos he]
    let d' : DoubledArrow p →₀ ℕ := M • d - chartSectionExp p hp c
    have hadd : chartSectionExp p hp c + d' = M • d := add_tsub_cancel_of_le hle
    have hwd' : monomialWeight p d' = (M * n - 1) • kingWeight p := by
      have h1 : monomialWeight p (chartSectionExp p hp c) + monomialWeight p d' =
          (M * n) • kingWeight p := by
        simp only [monomialWeight_eq, ← map_add, hadd, map_nsmul]
        rw [← monomialWeight_eq, hwd, mul_smul]
      rw [monomialWeight_chartSectionExp] at h1
      have hmn : 1 ≤ M * n := Nat.mul_pos (Nat.succ_pos _) hn
      have h2 : kingWeight p + (M * n - 1) • kingWeight p = (M * n) • kingWeight p := by
        nth_rw 1 [← one_smul ℕ (kingWeight p)]; rw [← add_smul]; congr 1; omega
      exact add_left_cancel (h1.trans h2.symm)
    have hqhom := MvPolynomial.isWeightedHomogeneous_monomial (arrowWeight p) d' (P.coeff d ^ M)
      hwd'
    refine ⟨M, ?_⟩
    have hpow : reconSemiInvMk k hp hhom ^ M =
        chartSectionRecon k p hp c * reconSemiInvMk k hp hqhom := by
      apply Subtype.ext
      simp only [Subalgebra.coe_pow, Subalgebra.coe_mul, reconSemiInvMk_val,
        chartSectionRecon_val, ← map_pow, ← map_mul]
      congr 1
      rw [MvPolynomial.monomial_pow, chartSectionPoly_eq_monomial,
        MvPolynomial.monomial_mul_monomial, hadd, one_mul]
    rw [hpow]; exact Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨c, rfl⟩)
  have hsum_rad : (∑ d ∈ P.support.attach,
      reconSemiInvMk k hp (n := n)
        (MvPolynomial.isWeightedHomogeneous_monomial _ _ _
          (hP (MvPolynomial.mem_support_iff.mp d.2)))) ∈
      (Ideal.span (Set.range (chartSectionRecon k p hp))).radical :=
    Ideal.sum_mem _ fun d _ ↦ (hmono d.1 d.2).2
  convert hsum_rad using 1
  apply Subtype.ext
  have hPeq' : (f : mathscrR k p) = mathscrRMk k p P := hPeq.symm
  change (f : mathscrR k p) = (reconSemiInvRing k p hp).val _
  rw [map_sum, hPeq']
  conv_lhs => rw [P.as_sum]
  rw [map_sum, ← Finset.sum_attach P.support]
  exact Finset.sum_congr rfl fun _ _ ↦ rfl
/-- Every positive-degree homogeneous element of `deformedSemiInvRing k p hp γ` lies in the
radical of the ideal generated by `chartSectionDeformed k p hp γ c`. -/
theorem exists_pow_mem_span_chartSections_deformed (k : Type*) [CommRing k] (p : Fin 3 → ℕ)
    (hp : ∀ i, 0 < p i) (γ : DeformParams k p) {n : ℕ} (hn : 0 < n)
    {g : deformedSemiInvRing k p hp γ} (hg : g ∈ deformedSemiInvGrading k p hp γ n) :
    g ∈ (Ideal.span (Set.range (chartSectionDeformed k p hp γ))).radical := by
  obtain ⟨f, hf, rfl⟩ := exists_reconToDeformedSemiInvHom_eq k hg
  obtain ⟨N, hN⟩ := exists_pow_mem_span_chartSections_recon k p hp hn hf
  refine ⟨N, ?_⟩; rw [← map_pow]
  have hmap := Ideal.mem_map_of_mem (reconToDeformedSemiInvHom k p hp γ).toRingHom hN
  rw [Ideal.map_span, ← Set.range_comp] at hmap; exact hmap
private theorem iSup_basicOpen_eq_top_of_radical {A : Type u} {σ : Type*} [CommRing A]
    [SetLike σ A] [AddSubgroupClass σ A] (𝒜 : ℕ → σ) [GradedRing 𝒜] {ι : Type*} (s : ι → A)
    (hrad : ∀ n > 0, ∀ f ∈ 𝒜 n, f ∈ (Ideal.span (Set.range s)).radical) :
    ⨆ i : ι, AlgebraicGeometry.Proj.basicOpen 𝒜 (s i) = ⊤ := by
  classical
  refine top_le_iff.mp fun x _ ↦ TopologicalSpace.Opens.mem_iSup.mpr ?_
  by_contra! h
  simp only [AlgebraicGeometry.Proj.mem_basicOpen, Decidable.not_not] at h
  have hspan : Ideal.span (Set.range s) ≤ x.asHomogeneousIdeal.toIdeal := by
    rw [Ideal.span_le, Set.range_subset_iff]; exact h
  have hrad_le : (Ideal.span (Set.range s)).radical ≤ x.asHomogeneousIdeal.toIdeal :=
    (Ideal.radical_mono hspan).trans_eq x.isPrime.isRadical.radical
  exact x.not_irrelevant_le
    ((HomogeneousIdeal.toIdeal_irrelevant_le 𝒜).mpr fun n hn f hf ↦ hrad_le (hrad n hn f hf))
/-- The standard open charts `V^1_{i,j}, V^2_{i,j}, V^3_{i,j}` cover `moduliRecon k p hp`. -/
theorem lemma_cover_moduliRecon (k : Type u) [CommRing k] (p : Fin 3 → ℕ) (hp : ∀ i, 0 < p i) :
    ⨆ c : ChartIndex p, chartOpenRecon k p hp c = ⊤ :=
  iSup_basicOpen_eq_top_of_radical (reconSemiInvGrading k p hp) (chartSectionRecon k p hp)
    fun _ hn _ hf ↦ exists_pow_mem_span_chartSections_recon k p hp hn hf
/-- The standard open charts `V^1_{i,j}, V^2_{i,j}, V^3_{i,j}` cover `moduliDeformed k p hp γ`. -/
theorem lemma_cover_moduliDeformed (k : Type u) [CommRing k] (p : Fin 3 → ℕ) (hp : ∀ i, 0 < p i)
    (γ : DeformParams k p) :
    ⨆ c : ChartIndex p, chartOpenDeformed k p hp γ c = ⊤ :=
  iSup_basicOpen_eq_top_of_radical (deformedSemiInvGrading k p hp γ)
    (chartSectionDeformed k p hp γ)
    fun _ hn _ hg ↦ exists_pow_mem_span_chartSections_deformed k p hp γ hn hg
/-- Linear map assigned by a `DoubledStarQuiver p` representation `M` to an arrow `e`. -/
noncomputable def arrowMap {k : Type*} [Ring k] {p : Fin 3 → ℕ}
    (M : TauCeti.QuiverRep k (DoubledStarQuiver p)) :
    (e : DoubledArrow p) →
      TauCeti.QuiverRep.vertexSpace k (DoubledStarQuiver p) M
          (Quiver.Symmetrify.of.obj (doubledArrowTail p e)) →ₗ[k]
        TauCeti.QuiverRep.vertexSpace k (DoubledStarQuiver p) M
          (Quiver.Symmetrify.of.obj (doubledArrowHead p e))
  | .inl a => TauCeti.QuiverRep.mapₗ k (DoubledStarQuiver p) M (downHom p a.1 a.2).toPath
  | .inr a => TauCeti.QuiverRep.mapₗ k (DoubledStarQuiver p) M (upHom p a.1 a.2).toPath
private theorem comp_ne_zero_of_finrank_one {k U V W : Type*} [Field k]
    [AddCommGroup U] [Module k U] [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
    (hV : Module.finrank k V = 1) {f : U →ₗ[k] V} {g : V →ₗ[k] W} (hf : f ≠ 0) (hg : g ≠ 0) :
    g.comp f ≠ 0 := by
  have hr : LinearMap.range f = ⊤ :=
    submodule_eq_top_of_ne_bot_of_finrank_one hV fun hbot ↦ hf (LinearMap.range_eq_bot.mp hbot)
  intro hcomp; apply hg; ext y
  obtain ⟨x, rfl⟩ := LinearMap.mem_range.mp (hr.symm ▸ Submodule.mem_top : y ∈ LinearMap.range f)
  exact LinearMap.congr_fun hcomp x
private theorem arrowReach_of_map_path_ne_zero {k : Type*} [Field k] {p : Fin 3 → ℕ}
    {M : TauCeti.QuiverRep k (DoubledStarQuiver p)} {u v : DoubledStarQuiver p}
    (q : Quiver.Path u v) (hq : TauCeti.QuiverRep.mapₗ k (DoubledStarQuiver p) M q ≠ 0) :
    ArrowReach p {e | arrowMap M e ≠ 0} u v := by
  induction q with
  | nil => exact .refl
  | cons q a ih =>
    have hcomp := TauCeti.QuiverRep.mapₗ_comp k (DoubledStarQuiver p) M q a.toPath
    rw [show q.cons a = q.comp a.toPath from rfl, hcomp] at hq
    have hq' : TauCeti.QuiverRep.mapₗ k (DoubledStarQuiver p) M q ≠ 0 := fun h0 ↦
      hq (by rw [h0, LinearMap.comp_zero])
    have ha' : TauCeti.QuiverRep.mapₗ k (DoubledStarQuiver p) M a.toPath ≠ 0 := fun h0 ↦
      hq (by rw [h0, LinearMap.zero_comp])
    rcases a with ⟨e, rfl, rfl⟩ | ⟨e, rfl, rfl⟩
    · exact .step (.inl e) ha' rfl rfl (ih hq')
    · exact .step (.inr e) ha' rfl rfl (ih hq')
private theorem exists_nonzero_path_of_arrowReach {k : Type*} [Field k] {p : Fin 3 → ℕ}
    {M : TauCeti.QuiverRep k (DoubledStarQuiver p)} (hdim : TauCeti.dimVector M = fun _ ↦ 1)
    {u v : StarVertex p} (h : ArrowReach p {e | arrowMap M e ≠ 0} u v) :
    ∃ q : Quiver.Path (Quiver.Symmetrify.of.obj u) (Quiver.Symmetrify.of.obj v),
      TauCeti.QuiverRep.mapₗ k (DoubledStarQuiver p) M q ≠ 0 := by
  induction h with
  | refl =>
    refine ⟨.nil, fun h0 ↦ ?_⟩
    rw [TauCeti.QuiverRep.mapₗ_nil] at h0
    have : Nontrivial (M.obj (Quiver.Symmetrify.of.obj u)) :=
      Module.nontrivial_of_finrank_pos ((finrank_vertex_eq_one hdim _) ▸ one_pos)
    obtain ⟨x, hx0⟩ := exists_ne (0 : M.obj (Quiver.Symmetrify.of.obj u))
    exact hx0 (LinearMap.congr_fun h0 x)
  | step e he ht hh _ ih =>
    subst ht; subst hh; obtain ⟨q, hq⟩ := ih
    rcases e with a | a
    · let q' : Quiver.Path (Quiver.Symmetrify.of.obj u)
          (Quiver.Symmetrify.of.obj (arrowSource p a.1 a.2)) := q
      refine ⟨q'.comp (downHom p a.1 a.2).toPath, ?_⟩
      change TauCeti.QuiverRep.mapₗ k (DoubledStarQuiver p) M
        (q'.comp (downHom p a.1 a.2).toPath) ≠ 0
      rw [TauCeti.QuiverRep.mapₗ_comp]
      exact comp_ne_zero_of_finrank_one (finrank_vertex_eq_one hdim _) hq he
    · let q' : Quiver.Path (Quiver.Symmetrify.of.obj u)
          (Quiver.Symmetrify.of.obj (arrowTarget p a.1 a.2)) := q
      refine ⟨q'.comp (upHom p a.1 a.2).toPath, ?_⟩
      change TauCeti.QuiverRep.mapₗ k (DoubledStarQuiver p) M
        (q'.comp (upHom p a.1 a.2).toPath) ≠ 0
      rw [TauCeti.QuiverRep.mapₗ_comp]
      exact comp_ne_zero_of_finrank_one (finrank_vertex_eq_one hdim _) hq he
private theorem arrowReach_chartTreePath {p : Fin 3 → ℕ} (hp : ∀ i, 0 < p i) (c : ChartIndex p)
    (v : StarVertex p) : ArrowReach p (chartTreeArrows p c) .top v := by
  have hgen : ∀ {u w : DoubledStarQuiver p} (q : Quiver.Path u w),
      (∀ e, 0 < treePathExp q e → e ∈ chartTreeArrows p c) →
        ArrowReach p (chartTreeArrows p c) u w := fun q hq ↦ by
    induction q with
    | nil => exact .refl
    | cons q a ih =>
      have hq' : ∀ e, 0 < treePathExp q e → e ∈ chartTreeArrows p c := fun e he ↦
        hq e (by rw [treePathExp, Finsupp.add_apply]; omega)
      have ha : (doubledArrowEquiv p).symm ⟨_, _, a⟩ ∈ chartTreeArrows p c :=
        hq _ (by rw [treePathExp, Finsupp.add_apply, Finsupp.single_eq_same]; omega)
      rcases a with ⟨e, rfl, rfl⟩ | ⟨e, rfl, rfl⟩
      · exact .step (.inl e) ha rfl rfl (ih hq')
      · exact .step (.inr e) ha rfl rfl (ih hq')
  exact hgen (chartTreePath p hp c v) fun _ he ↦ treePathExp_chartTreePath_mem hp c v he
/-- Point-level covering corollary: a `(1, …, 1)`-dimensional representation `M` of
`DoubledStarQuiver p` over a field `k` is King `kingWeightDoubled p`-stable if and only if every
arrow in the spanning tree of some standard chart `c : ChartIndex p` acts by a nonzero map. -/
theorem exists_chartIndex_of_isKingStable {k : Type*} [Field k] {p : Fin 3 → ℕ}
    (hp : ∀ i, 0 < p i) {M : TauCeti.QuiverRep k (DoubledStarQuiver p)}
    (hdim : TauCeti.dimVector M = fun _ ↦ 1) :
    TauCeti.IsKingStable (kingWeightDoubled p) M ↔
      ∃ c : ChartIndex p, ∀ e ∈ chartTreeArrows p c, arrowMap M e ≠ 0 := by
  rw [isKingStable_iff_exists_nonzero_path_from_top hdim]
  constructor
  · intro hpath
    exact exists_chartIndex_of_reachable hp fun v ↦
      let ⟨q, hq⟩ := hpath v
      arrowReach_of_map_path_ne_zero q hq
  · rintro ⟨c, hc⟩ v
    exact exists_nonzero_path_of_arrowReach hdim
      ((arrowReach_chartTreePath hp c v).mono fun _ he ↦ hc _ he)
end Covering

end Papers.arxiv_2309_02982
