module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Flavia Esposito, Laura Selicato, Caterina
   Sportelli, "Theoretical aspects in penalty hyperparameters optimization", arXiv:2301.13542,
   https://arxiv.org/abs/2301.13542, DOI: https://doi.org/10.1007/s00009-023-02497-w. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Variational.DirectMethod

import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.InnerProductSpace.Orthonormal
import Mathlib.LinearAlgebra.Dimension.Finite
import TauCeti.Topology.Algebra.Module.WeakSpace

/-!
# Abstract Existence Theorems in Real Hilbert Spaces

This module formalizes Section 4.1 (Abstract Existence Theorem) of Flavia Esposito, Laura Selicato,
and Caterina Sportelli, *Theoretical aspects in penalty hyperparameters optimization*
(`arXiv:2301.13542`), bridging their variational definitions to `Mathlib` and `TauCeti` on real
seminormed and Hilbert spaces.

## Main declarations

- **Topological and sequential lower semicontinuity**:
  - `Papers.arxiv_2301_13542.lowerSemicontinuous_iff_isClosed_sublevel_real`: equivalence between
    Mathlib's `LowerSemicontinuous` for `EReal`-valued functionals and closedness of all real
    sublevel sets.
  - `Papers.arxiv_2301_13542.lowerSemicontinuous_weakSpace_iff_isClosed_sublevel_real`,
    `Papers.arxiv_2301_13542.lowerSemicontinuous_of_weakSpace`: weak topological lower
    semicontinuity via weakly closed real sublevels and comparison with strong lower
    semicontinuity.
  - `Papers.arxiv_2301_13542.IsStrongSeqLowerSemicontinuous`,
    `Papers.arxiv_2301_13542.isStrongSeqLowerSemicontinuous_of_lowerSemicontinuous`,
    `Papers.arxiv_2301_13542.isStrongSeqLowerSemicontinuous_iff_lowerSemicontinuous`,
    `Papers.arxiv_2301_13542.isStrongSeqLowerSemicontinuous_of_isWeakSeqLowerSemicontinuous`:
    strong sequential lower semicontinuity, equivalence with lower semicontinuity on sequential
    spaces, and implication from `TauCeti.IsWeakSeqLowerSemicontinuous`.
- **Epigraph characterization and Mazur bridges**:
  - `Papers.arxiv_2301_13542.realEpigraph`,
    `Papers.arxiv_2301_13542.tendsto_toWeakSpace_prod_iff`,
    `Papers.arxiv_2301_13542.isWeakSeqLowerSemicontinuous_iff_isWeakSeqClosed_epigraph`:
    characterization of weak convergence on `Λ × ℝ` and equivalence between sequential weak lower
    semicontinuity of `J : Λ → ℝ` and sequential weak closedness of its epigraph in `Λ × ℝ`.
  - `Papers.arxiv_2301_13542.isWeakSeqClosed_of_isClosed_convex`,
    `Papers.arxiv_2301_13542.isClosed_of_isWeakSeqClosed`,
    `Papers.arxiv_2301_13542.lowerSemicontinuous_of_isWeakSeqLowerSemicontinuous`,
    `Papers.arxiv_2301_13542.isWeakSeqLowerSemicontinuous_of_lowerSemicontinuous_convex`: weak
    sequential closedness of closed convex sets and sequential weak lower semicontinuity of lower
    semicontinuous convex functionals.
- **Generalized Weierstrass theorems and coercivity**:
  - `Papers.arxiv_2301_13542.exists_minimizer_hilbert_bounded`: existence of a minimizer of a
    lower semicontinuous convex functional on a nonempty, closed, bounded, convex subset of a real
    Hilbert space.
  - `Papers.arxiv_2301_13542.IsCoercive`,
    `Papers.arxiv_2301_13542.isCoercive_iff_isNormCoercive`,
    `Papers.arxiv_2301_13542.exists_closedBall_minimizers_subset`: norm coercivity at infinity,
    equivalence with `TauCeti.IsNormCoercive`, and closed-ball localization of sublevel sets and
    minimizers.
  - `Papers.arxiv_2301_13542.exists_minimizer_hilbert_coercive`: existence of a minimizer on an
    unbounded nonempty closed convex subset of a real Hilbert space under coercivity.
- **Infinite-dimensional Hilbert space witnesses**:
  - `Papers.arxiv_2301_13542.not_finiteDimensional_l2_nat`,
    `Papers.arxiv_2301_13542.not_isCompact_closedBall_l2_nat`,
    `Papers.arxiv_2301_13542.exists_l2_bounded_and_coercive_minimizer_witness`: concrete
    non-degenerate witnesses on `ℓ²(ℕ; ℝ)` satisfying all hypotheses of both existence theorems
    simultaneously.

## Source correspondence

Read against `main.tex` (`arXiv:2301.13542`), Section 4.1:

- Definition 1 (closed sublevel sets):
  `Papers.arxiv_2301_13542.lowerSemicontinuous_iff_isClosed_sublevel_real`.
- Definition 2 (strong vs. weak lower semicontinuity):
  `Papers.arxiv_2301_13542.lowerSemicontinuous_weakSpace_iff_isClosed_sublevel_real`,
  `Papers.arxiv_2301_13542.lowerSemicontinuous_of_weakSpace`.
- Definition 3: `Papers.arxiv_2301_13542.IsStrongSeqLowerSemicontinuous`,
  `Papers.arxiv_2301_13542.isStrongSeqLowerSemicontinuous_iff_lowerSemicontinuous`,
  `TauCeti.IsWeakSeqLowerSemicontinuous`.
- Proposition 3 (epigraph characterization): `Papers.arxiv_2301_13542.realEpigraph`,
  `Papers.arxiv_2301_13542.tendsto_toWeakSpace_prod_iff`,
  `Papers.arxiv_2301_13542.isWeakSeqLowerSemicontinuous_iff_isWeakSeqClosed_epigraph`.
- Proposition 4 and subsequent remark:
  `Papers.arxiv_2301_13542.isWeakSeqClosed_of_isClosed_convex`,
  `Papers.arxiv_2301_13542.isClosed_of_isWeakSeqClosed`,
  `Papers.arxiv_2301_13542.lowerSemicontinuous_of_isWeakSeqLowerSemicontinuous`.
- Proposition 5:
  `Papers.arxiv_2301_13542.isWeakSeqLowerSemicontinuous_of_lowerSemicontinuous_convex`.
- Theorem 6: `Papers.arxiv_2301_13542.exists_minimizer_hilbert_bounded`.
- Remark 3 and coercivity definition: `Papers.arxiv_2301_13542.IsCoercive`,
  `Papers.arxiv_2301_13542.isCoercive_iff_isNormCoercive`,
  `Papers.arxiv_2301_13542.exists_closedBall_minimizers_subset`.
- Corollary 2: `Papers.arxiv_2301_13542.exists_minimizer_hilbert_coercive`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2301_13542

open Bornology Filter Function Metric Set Topology

/-! ### Lower semicontinuity and sequential lower semicontinuity -/

section Semicontinuity

/-- An extended-real functional `J : Λ → EReal` on a topological space is lower semicontinuous if
and only if every real sublevel set `{x : Λ | J x ≤ (a : EReal)}` (`a : ℝ`) is closed. -/
theorem lowerSemicontinuous_iff_isClosed_sublevel_real {Λ : Type*} [TopologicalSpace Λ]
    {J : Λ → EReal} :
    LowerSemicontinuous J ↔ ∀ a : ℝ, IsClosed {x : Λ | J x ≤ (a : EReal)} := by
  refine ⟨fun hJ a ↦ hJ.isClosed_preimage (a : EReal), fun hclosed ↦ ?_⟩
  rw [lowerSemicontinuous_iff_isClosed_preimage]
  intro c
  induction c with
  | top =>
    have huniv : J ⁻¹' Iic (⊤ : EReal) = univ := by ext x; simp
    exact huniv ▸ isClosed_univ
  | coe a => exact hclosed a
  | bot =>
    have hbot : J ⁻¹' Iic (⊥ : EReal) = ⋂ n : ℕ, {x : Λ | J x ≤ (-(n : ℝ) : EReal)} := by
      ext x
      simp only [mem_preimage, mem_Iic, le_bot_iff, mem_iInter, mem_ofPred_eq]
      refine ⟨fun hx n ↦ hx ▸ bot_le, fun hx ↦ ?_⟩
      induction hJx : J x with
      | bot => rfl
      | top => exact False.elim (not_le_of_gt (EReal.coe_lt_top (-(0 : ℕ) : ℝ)) (hJx ▸ hx 0))
      | coe r =>
        obtain ⟨n, hn⟩ := exists_nat_gt (-r)
        linarith [EReal.coe_le_coe_iff.mp (hJx ▸ hx n)]
    exact hbot ▸ isClosed_iInter fun n ↦ hclosed (-(n : ℝ))

/-- A functional `J : Λ → EReal` on a real topological vector space is lower semicontinuous for the
weak topology if and only if every real sublevel set `{x : Λ | J x ≤ (a : EReal)}` has closed image
in `WeakSpace ℝ Λ`. -/
theorem lowerSemicontinuous_weakSpace_iff_isClosed_sublevel_real
    {Λ : Type*} [AddCommMonoid Λ] [Module ℝ Λ] [TopologicalSpace Λ] {J : Λ → EReal} :
    LowerSemicontinuous (fun w : WeakSpace ℝ Λ ↦ J ((toWeakSpace ℝ Λ).symm w)) ↔
      ∀ a : ℝ, IsClosed (toWeakSpace ℝ Λ '' {x : Λ | J x ≤ (a : EReal)}) := by
  rw [lowerSemicontinuous_iff_isClosed_sublevel_real]
  refine forall_congr' fun a ↦ ?_
  have heq : {w : WeakSpace ℝ Λ | J ((toWeakSpace ℝ Λ).symm w) ≤ (a : EReal)} =
      toWeakSpace ℝ Λ '' {x : Λ | J x ≤ (a : EReal)} := by
    rw [(toWeakSpace ℝ Λ).image_eq_preimage_symm]
    rfl
  rw [heq]

/-- Every functional `J : Λ → EReal` that is lower semicontinuous for the weak topology is also
lower semicontinuous for the original topology. -/
theorem lowerSemicontinuous_of_weakSpace
    {Λ : Type*} [AddCommMonoid Λ] [Module ℝ Λ] [TopologicalSpace Λ] {J : Λ → EReal}
    (hJ : LowerSemicontinuous (fun w : WeakSpace ℝ Λ ↦ J ((toWeakSpace ℝ Λ).symm w))) :
    LowerSemicontinuous J := by
  simpa only [Function.comp_def, toWeakSpaceCLM_eq_toWeakSpace, LinearEquiv.symm_apply_apply] using
    hJ.comp (toWeakSpaceCLM ℝ Λ).continuous

/-- Strong sequential lower semicontinuity of an extended-real functional `J : Λ → EReal` on a
topological space: `J x ≤ liminf_{n → ∞} J (u n)` whenever `u n → x`. -/
def IsStrongSeqLowerSemicontinuous {Λ : Type*} [TopologicalSpace Λ] (J : Λ → EReal) : Prop :=
  ∀ ⦃x : Λ⦄ ⦃u : ℕ → Λ⦄, Tendsto u atTop (𝓝 x) → J x ≤ liminf (fun n ↦ J (u n)) atTop

/-- Definitional characterization of `Papers.arxiv_2301_13542.IsStrongSeqLowerSemicontinuous`. -/
theorem isStrongSeqLowerSemicontinuous_def {Λ : Type*} [TopologicalSpace Λ] (J : Λ → EReal) :
    IsStrongSeqLowerSemicontinuous J ↔
      ∀ ⦃x : Λ⦄ ⦃u : ℕ → Λ⦄, Tendsto u atTop (𝓝 x) → J x ≤ liminf (fun n ↦ J (u n)) atTop :=
  Iff.rfl

/-- Simp characterization of `Papers.arxiv_2301_13542.IsStrongSeqLowerSemicontinuous`. -/
@[simp, grind =]
theorem isStrongSeqLowerSemicontinuous_iff {Λ : Type*} [TopologicalSpace Λ] {J : Λ → EReal} :
    IsStrongSeqLowerSemicontinuous J ↔
      ∀ ⦃x : Λ⦄ ⦃u : ℕ → Λ⦄, Tendsto u atTop (𝓝 x) → J x ≤ liminf (fun n ↦ J (u n)) atTop :=
  Iff.rfl

/-- Every lower semicontinuous functional `J : Λ → EReal` on a topological space is strongly
sequentially lower semicontinuous. -/
theorem isStrongSeqLowerSemicontinuous_of_lowerSemicontinuous
    {Λ : Type*} [TopologicalSpace Λ] {J : Λ → EReal} (hJ : LowerSemicontinuous J) :
    IsStrongSeqLowerSemicontinuous J :=
  fun x _ hu ↦ (hJ.le_liminf x).trans (liminf_le_liminf_of_le hu)

/-- On any sequential topological space (including all metric and seminormed spaces), strong
sequential lower semicontinuity of `J : Λ → EReal` is equivalent to lower semicontinuity. -/
theorem isStrongSeqLowerSemicontinuous_iff_lowerSemicontinuous
    {Λ : Type*} [TopologicalSpace Λ] [SequentialSpace Λ] {J : Λ → EReal} :
    IsStrongSeqLowerSemicontinuous J ↔ LowerSemicontinuous J := by
  refine ⟨fun hJ ↦ lowerSemicontinuous_iff_isClosed_preimage.mpr fun c ↦ ?_,
    isStrongSeqLowerSemicontinuous_of_lowerSemicontinuous⟩
  refine isSeqClosed_iff_isClosed.mp fun u x hu hlim ↦ ?_
  exact (hJ hlim).trans ((liminf_le_liminf (Eventually.of_forall hu)).trans_eq (liminf_const c))

/-- Every sequentially weakly lower semicontinuous functional on a real seminormed space is
strongly sequentially lower semicontinuous. -/
theorem isStrongSeqLowerSemicontinuous_of_isWeakSeqLowerSemicontinuous
    {Λ : Type*} [SeminormedAddCommGroup Λ] [NormedSpace ℝ Λ] {J : Λ → EReal}
    (hJ : TauCeti.IsWeakSeqLowerSemicontinuous J) : IsStrongSeqLowerSemicontinuous J :=
  isStrongSeqLowerSemicontinuous_of_lowerSemicontinuous hJ.lowerSemicontinuous

end Semicontinuity

/-! ### Epigraph characterization and Mazur bridges -/

section EpigraphAndMazur

/-- The real epigraph `{(x, t) : Λ × ℝ | J x ≤ t}` of a real-valued functional `J : Λ → ℝ`. -/
def realEpigraph {Λ : Type*} (J : Λ → ℝ) : Set (Λ × ℝ) := {p | J p.1 ≤ p.2}

/-- Definitional equality expanding `Papers.arxiv_2301_13542.realEpigraph`. -/
theorem realEpigraph_def {Λ : Type*} (J : Λ → ℝ) :
    realEpigraph J = {p | J p.1 ≤ p.2} := rfl

/-- Simp characterization of membership in `Papers.arxiv_2301_13542.realEpigraph`. -/
@[simp, grind =]
theorem mem_realEpigraph_iff {Λ : Type*} {J : Λ → ℝ} {p : Λ × ℝ} :
    p ∈ realEpigraph J ↔ J p.1 ≤ p.2 := Iff.rfl

/-- Convergence in `WeakSpace ℝ (Λ × ℝ)` is equivalent to weak convergence in `Λ` together with
real convergence in `ℝ`. -/
theorem tendsto_toWeakSpace_prod_iff {α Λ : Type*} [AddCommMonoid Λ] [Module ℝ Λ]
    [TopologicalSpace Λ] {l : Filter α} {u : α → Λ} {t : α → ℝ} {x : Λ} {r : ℝ} :
    Tendsto (fun n ↦ toWeakSpace ℝ (Λ × ℝ) (u n, t n)) l (𝓝 (toWeakSpace ℝ (Λ × ℝ) (x, r))) ↔
      Tendsto (fun n ↦ toWeakSpace ℝ Λ (u n)) l (𝓝 (toWeakSpace ℝ Λ x)) ∧
        Tendsto t l (𝓝 r) := by
  rw [_root_.TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto,
    _root_.TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto]
  constructor
  · intro hlim
    refine ⟨fun f ↦ ?_, ?_⟩
    · simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst'] using
        hlim (f.comp (ContinuousLinearMap.fst ℝ Λ ℝ))
    · simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
        ContinuousLinearMap.coe_snd'] using hlim ((ContinuousLinearMap.id ℝ ℝ).comp
          (ContinuousLinearMap.snd ℝ Λ ℝ))
  · rintro ⟨hu, ht⟩ φ
    have h1 := hu (φ.comp (ContinuousLinearMap.inl ℝ Λ ℝ))
    have h2 : Tendsto (fun n ↦ φ.comp (ContinuousLinearMap.inr ℝ Λ ℝ) (t n)) l
        (𝓝 (φ.comp (ContinuousLinearMap.inr ℝ Λ ℝ) r)) :=
      (φ.comp (ContinuousLinearMap.inr ℝ Λ ℝ)).continuous.continuousAt.tendsto.comp ht
    simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply,
      ContinuousLinearMap.inr_apply, ← map_add, Prod.mk_add_mk, add_zero, zero_add] using
      h1.add h2

/-- A real-valued functional `J : Λ → ℝ` on a real seminormed space is sequentially weakly lower
semicontinuous if and only if its epigraph `{p : Λ × ℝ | J p.1 ≤ p.2}` is sequentially weakly
closed in `Λ × ℝ`. -/
theorem isWeakSeqLowerSemicontinuous_iff_isWeakSeqClosed_epigraph
    {Λ : Type*} [SeminormedAddCommGroup Λ] [NormedSpace ℝ Λ] {J : Λ → ℝ} :
    TauCeti.IsWeakSeqLowerSemicontinuous (fun x ↦ (J x : EReal)) ↔
      TauCeti.IsWeakSeqClosed (realEpigraph J) := by
  constructor
  · intro hJ
    rw [TauCeti.isWeakSeqLowerSemicontinuous_iff] at hJ
    rw [TauCeti.isWeakSeqClosed_iff]
    intro p q hp hlim
    rw [tendsto_toWeakSpace_prod_iff] at hlim
    have hle : (J q.1 : EReal) ≤ liminf (fun n ↦ (J (p n).1 : EReal)) atTop := hJ hlim.1
    have hmono : liminf (fun n ↦ (J (p n).1 : EReal)) atTop ≤
        liminf (fun n ↦ ((p n).2 : EReal)) atTop :=
      liminf_le_liminf (Eventually.of_forall fun n ↦ EReal.coe_le_coe_iff.mpr (hp n))
    have ht : Tendsto (fun n ↦ ((p n).2 : EReal)) atTop (𝓝 (q.2 : EReal)) :=
      (continuous_coe_real_ereal.tendsto q.2).comp hlim.2
    exact mem_realEpigraph_iff.mpr <| EReal.coe_le_coe_iff.mp <|
      (hle.trans hmono).trans_eq ht.liminf_eq
  · intro hepi
    rw [TauCeti.isWeakSeqClosed_iff] at hepi
    rw [TauCeti.isWeakSeqLowerSemicontinuous_iff]
    intro x u hu
    set L : EReal := liminf (fun n ↦ (J (u n) : EReal)) atTop
    cases hL : L with
    | top => exact le_top
    | coe r =>
      have hfreq : ∀ k : ℕ, ∃ᶠ n in atTop,
          (J (u n) : EReal) < ((r + 1 / ((k : ℝ) + 1) : ℝ) : EReal) := fun k ↦ by
        refine frequently_lt_of_liminf_lt (by isBoundedDefault) ?_
        change L < _
        rw [hL]
        exact EReal.coe_lt_coe_iff.mpr (lt_add_of_pos_right r (by positivity))
      obtain ⟨σ, hσ_mono, hσ⟩ := extraction_forall_of_frequently hfreq
      set t : ℕ → ℝ := fun k ↦ r + 1 / ((k : ℝ) + 1)
      have ht_mem (k : ℕ) : (u (σ k), t k) ∈ realEpigraph J :=
        mem_realEpigraph_iff.mpr (EReal.coe_lt_coe_iff.mp (hσ k)).le
      have hu_sub : Tendsto (fun k ↦ toWeakSpace ℝ Λ (u (σ k))) atTop (𝓝 (toWeakSpace ℝ Λ x)) :=
        hu.comp hσ_mono.tendsto_atTop
      have ht_lim : Tendsto t atTop (𝓝 r) := by
        simpa only [add_zero] using
          tendsto_const_nhds.add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
      have hmem := hepi ht_mem (tendsto_toWeakSpace_prod_iff.mpr ⟨hu_sub, ht_lim⟩)
      exact EReal.coe_le_coe_iff.mpr (mem_realEpigraph_iff.mp hmem)
    | bot =>
      have hfreq : ∃ᶠ n in atTop, (J (u n) : EReal) < ((J x - 1 : ℝ) : EReal) := by
        refine frequently_lt_of_liminf_lt (by isBoundedDefault) ?_
        change L < _
        rw [hL]
        exact EReal.bot_lt_coe _
      obtain ⟨σ, hσ_mono, hσ⟩ := extraction_of_frequently_atTop hfreq
      have ht_mem (k : ℕ) : (u (σ k), J x - 1) ∈ realEpigraph J :=
        mem_realEpigraph_iff.mpr (EReal.coe_lt_coe_iff.mp (hσ k)).le
      have hmem := hepi ht_mem (tendsto_toWeakSpace_prod_iff.mpr
        ⟨hu.comp hσ_mono.tendsto_atTop, tendsto_const_nhds⟩)
      have hle : J x ≤ J x - 1 := mem_realEpigraph_iff.mp hmem
      linarith

/-- Every norm-closed convex subset of a real seminormed space is sequentially weakly closed. -/
theorem isWeakSeqClosed_of_isClosed_convex
    {Λ : Type*} [SeminormedAddCommGroup Λ] [NormedSpace ℝ Λ]
    {C : Set Λ} (hC : IsClosed C) (hconv : Convex ℝ C) : TauCeti.IsWeakSeqClosed C :=
  hC.isWeakSeqClosed_of_convex hconv

/-- Every sequentially weakly closed subset of a real seminormed space is norm-closed. -/
theorem isClosed_of_isWeakSeqClosed
    {Λ : Type*} [SeminormedAddCommGroup Λ] [NormedSpace ℝ Λ]
    {C : Set Λ} (hC : TauCeti.IsWeakSeqClosed C) : IsClosed C :=
  hC.isClosed

/-- Every sequentially weakly lower semicontinuous real-valued functional on a real seminormed
space is strongly lower semicontinuous. -/
theorem lowerSemicontinuous_of_isWeakSeqLowerSemicontinuous
    {Λ : Type*} [SeminormedAddCommGroup Λ] [NormedSpace ℝ Λ] {J : Λ → ℝ}
    (hJ : TauCeti.IsWeakSeqLowerSemicontinuous (fun x ↦ (J x : EReal))) :
    LowerSemicontinuous J := by
  refine lowerSemicontinuous_iff_isClosed_preimage.mpr fun a ↦ ?_
  have heq : J ⁻¹' Iic a = (fun x ↦ (J x : EReal)) ⁻¹' Iic (a : EReal) := by
    ext x
    simp
  rw [heq]
  exact hJ.lowerSemicontinuous.isClosed_preimage (a : EReal)

/-- Every strongly lower semicontinuous convex real-valued functional on a real seminormed space
is sequentially weakly lower semicontinuous. -/
theorem isWeakSeqLowerSemicontinuous_of_lowerSemicontinuous_convex
    {Λ : Type*} [SeminormedAddCommGroup Λ] [NormedSpace ℝ Λ] {J : Λ → ℝ}
    (hJ_lsc : LowerSemicontinuous J) (hJ_conv : ConvexOn ℝ Set.univ J) :
    TauCeti.IsWeakSeqLowerSemicontinuous (fun x ↦ (J x : EReal)) := by
  have hepi_closed : IsClosed (realEpigraph J) := by
    simpa only [realEpigraph_def] using hJ_lsc.isClosed_epigraph
  have hepi_conv : Convex ℝ (realEpigraph J) := by
    simpa only [realEpigraph_def, mem_univ, true_and] using hJ_conv.convex_epigraph
  exact isWeakSeqLowerSemicontinuous_iff_isWeakSeqClosed_epigraph.mpr
    (isWeakSeqClosed_of_isClosed_convex hepi_closed hepi_conv)

end EpigraphAndMazur

/-! ### Generalized Weierstrass theorems and coercivity -/

section HilbertExistence

private lemma isMinOn_eq_sInf_image {α : Type*} {C : Set α} {J : α → ℝ} {x₀ : α}
    (hx₀ : x₀ ∈ C) (hmin : IsMinOn J C x₀) : J x₀ = sInf (J '' C) :=
  le_antisymm
    (le_csInf ⟨J x₀, x₀, hx₀, rfl⟩ fun _ ⟨_, hy, hfy⟩ ↦ hfy ▸ isMinOn_iff.mp hmin _ hy)
    (csInf_le ⟨J x₀, fun _ ⟨_, hy, hfy⟩ ↦ hfy ▸ isMinOn_iff.mp hmin _ hy⟩ ⟨x₀, hx₀, rfl⟩)

/-- **Generalized Weierstrass existence theorem on bounded convex sets in Hilbert spaces.** If `C`
is a nonempty, closed, bounded, convex subset of a real Hilbert space `Λ` and `J : Λ → ℝ` is lower
semicontinuous and convex on `Λ`, then `J` attains its minimum on `C`. -/
theorem exists_minimizer_hilbert_bounded
    {Λ : Type*} [NormedAddCommGroup Λ] [InnerProductSpace ℝ Λ] [CompleteSpace Λ]
    {C : Set Λ} (hC_ne : C.Nonempty) (hC_closed : IsClosed C) (hC_bdd : IsBounded C)
    (hC_conv : Convex ℝ C) {J : Λ → ℝ} (hJ_lsc : LowerSemicontinuous J)
    (hJ_conv : ConvexOn ℝ Set.univ J) :
    ∃ x₀ ∈ C, IsMinOn J C x₀ ∧ J x₀ = sInf (J '' C) := by
  have hrefl : Surjective (NormedSpace.inclusionInDoubleDual ℝ Λ) :=
    TauCeti.surjective_inclusionInDoubleDual_of_innerProductSpace
  have hJ_weak := (isWeakSeqLowerSemicontinuous_of_lowerSemicontinuous_convex hJ_lsc
    hJ_conv).isWeakSeqLowerSemicontinuousOn C
  obtain ⟨x₀, hx₀C, hmin_ereal, -⟩ := TauCeti.exists_isMinOn_of_isWeakSeqLowerSemicontinuousOn
    hrefl hC_ne (isWeakSeqClosed_of_isClosed_convex hC_closed hC_conv) hJ_weak (Or.inl hC_bdd)
  have hmin : IsMinOn J C x₀ :=
    isMinOn_iff.mpr fun y hy ↦ EReal.coe_le_coe_iff.mp (isMinOn_iff.mp hmin_ereal y hy)
  exact ⟨x₀, hx₀C, hmin, isMinOn_eq_sInf_image hx₀C hmin⟩

/-- A real-valued functional `J : Λ → ℝ` on a seminormed group is coercive if `J x → +∞` as
`‖x‖ → +∞` (along `Bornology.cobounded Λ`). -/
def IsCoercive {Λ : Type*} [SeminormedAddCommGroup Λ] (J : Λ → ℝ) : Prop :=
  Tendsto J (cobounded Λ) atTop

/-- Definitional characterization of `Papers.arxiv_2301_13542.IsCoercive`. -/
theorem isCoercive_def {Λ : Type*} [SeminormedAddCommGroup Λ] (J : Λ → ℝ) :
    IsCoercive J ↔ Tendsto J (cobounded Λ) atTop := Iff.rfl

/-- Simp characterization of `Papers.arxiv_2301_13542.IsCoercive` via large-norm strict lower
bounds. -/
@[simp, grind =]
theorem isCoercive_iff {Λ : Type*} [SeminormedAddCommGroup Λ] {J : Λ → ℝ} :
    IsCoercive J ↔ ∀ M : ℝ, ∃ R : ℝ, ∀ x : Λ, R < ‖x‖ → M < J x := by
  rw [isCoercive_def]
  simpa only [true_and, true_implies, mem_preimage, mem_Ioi] using
    (atTop_basis_Ioi.cobounded_of_norm (E := Λ)).tendsto_iff (atTop_basis_Ioi (α := ℝ))

/-- A real-valued functional `J : Λ → ℝ` is coercive if and only if its `EReal` extension is
norm-coercive in the sense of `TauCeti.IsNormCoercive`. -/
theorem isCoercive_iff_isNormCoercive {Λ : Type*} [SeminormedAddCommGroup Λ] {J : Λ → ℝ} :
    IsCoercive J ↔ TauCeti.IsNormCoercive (fun x ↦ (J x : EReal)) := by
  rw [isCoercive_def, TauCeti.isNormCoercive_iff_tendsto_cobounded,
    EReal.tendsto_nhds_top_iff_real, atTop_basis_Ioi.tendsto_right_iff]
  simp only [true_implies, mem_Ioi, EReal.coe_lt_coe_iff]

/-- Closed-ball localization under coercivity: if `J : Λ → ℝ` is coercive and `x₁ ∈ C`, then
there exists `r > 0` such that `x₁ ∈ C ∩ Metric.closedBall 0 r` and every `x ∈ C` with
`J x ≤ J x₁` (in particular any minimizer of `J` on `C`) lies in `C ∩ Metric.closedBall 0 r`. -/
theorem exists_closedBall_minimizers_subset
    {Λ : Type*} [SeminormedAddCommGroup Λ] {C : Set Λ} {J : Λ → ℝ}
    (hJ : IsCoercive J) {x₁ : Λ} (hx₁ : x₁ ∈ C) :
    ∃ r > 0, x₁ ∈ C ∩ closedBall (0 : Λ) r ∧
      ∀ x ∈ C, J x ≤ J x₁ → x ∈ C ∩ closedBall (0 : Λ) r := by
  obtain ⟨R, hR⟩ := isCoercive_iff.mp hJ (J x₁)
  have hsub : ∀ x ∈ C, J x ≤ J x₁ → x ∈ C ∩ closedBall (0 : Λ) (max R 1) := by
    refine fun x hxC hxle ↦ ⟨hxC, mem_closedBall_zero_iff.mpr ?_⟩
    by_contra! hgt
    exact not_lt_of_ge hxle (hR x ((le_max_left R 1).trans_lt hgt))
  exact ⟨max R 1, by positivity, hsub x₁ hx₁ le_rfl, hsub⟩

/-- **Generalized Weierstrass existence theorem on unbounded convex sets under coercivity.** If `C`
is a nonempty, closed, convex subset of a real Hilbert space `Λ` and `J : Λ → ℝ` is lower
semicontinuous, convex on `Λ`, and coercive, then `J` attains its minimum on `C`. -/
theorem exists_minimizer_hilbert_coercive
    {Λ : Type*} [NormedAddCommGroup Λ] [InnerProductSpace ℝ Λ] [CompleteSpace Λ]
    {C : Set Λ} (hC_ne : C.Nonempty) (hC_closed : IsClosed C) (hC_conv : Convex ℝ C)
    {J : Λ → ℝ} (hJ_lsc : LowerSemicontinuous J) (hJ_conv : ConvexOn ℝ Set.univ J)
    (hJ_coerc : IsCoercive J) :
    ∃ x₀ ∈ C, IsMinOn J C x₀ ∧ J x₀ = sInf (J '' C) := by
  obtain ⟨x₁, hx₁C⟩ := hC_ne
  obtain ⟨r, -, hx₁K, hr⟩ := exists_closedBall_minimizers_subset hJ_coerc hx₁C
  set K : Set Λ := C ∩ closedBall (0 : Λ) r
  obtain ⟨x₀, hx₀K, hx₀_minK, -⟩ := exists_minimizer_hilbert_bounded
    ⟨x₁, hx₁K⟩ (hC_closed.inter isClosed_closedBall)
    (isBounded_closedBall.subset inter_subset_right) (hC_conv.inter (convex_closedBall 0 r))
    hJ_lsc hJ_conv
  have hx₀_le_x₁ : J x₀ ≤ J x₁ := isMinOn_iff.mp hx₀_minK x₁ hx₁K
  have hmin : IsMinOn J C x₀ := isMinOn_iff.mpr fun x hxC ↦ by
    rcases le_or_gt (J x) (J x₁) with hle | hgt
    · exact isMinOn_iff.mp hx₀_minK x (hr x hxC hle)
    · exact hx₀_le_x₁.trans hgt.le
  exact ⟨x₀, hx₀K.1, hmin, isMinOn_eq_sInf_image hx₀K.1 hmin⟩

end HilbertExistence

/-! ### Infinite-dimensional Hilbert space witnesses -/

section Witnesses

private noncomputable def l2UnitVec (n : ℕ) : lp (fun _ : ℕ ↦ ℝ) 2 :=
  lp.single 2 n (1 : ℝ)

private lemma orthonormal_l2UnitVec : Orthonormal ℝ l2UnitVec := by
  rw [orthonormal_iff_ite]
  intro i j
  change @inner ℝ _ _ (lp.single (E := fun _ : ℕ ↦ ℝ) 2 i (1 : ℝ))
      (lp.single (E := fun _ : ℕ ↦ ℝ) 2 j (1 : ℝ)) = _
  rw [lp.inner_single_left, lp.single_apply]
  by_cases hij : i = j
  · subst hij
    simp [Pi.single_eq_same]
  · simp [hij]

/-- The real sequence Hilbert space `ℓ²(ℕ; ℝ) = lp (fun _ : ℕ ↦ ℝ) 2` is infinite-dimensional. -/
theorem not_finiteDimensional_l2_nat : ¬ FiniteDimensional ℝ (lp (fun _ : ℕ ↦ ℝ) 2) := fun _ ↦
  (Module.Finite.not_linearIndependent_of_infinite l2UnitVec)
    orthonormal_l2UnitVec.linearIndependent

/-- The closed unit ball in `ℓ²(ℕ; ℝ)` is not norm-compact, illustrating why the Heine–Borel
property fails in infinite-dimensional Hilbert spaces. -/
theorem not_isCompact_closedBall_l2_nat :
    ¬ IsCompact (closedBall (0 : lp (fun _ : ℕ ↦ ℝ) 2) 1) := by
  intro hK
  have hmem (n : ℕ) : l2UnitVec n ∈ closedBall (0 : lp (fun _ : ℕ ↦ ℝ) 2) 1 := by
    rw [mem_closedBall_zero_iff]
    exact (orthonormal_l2UnitVec.1 n).le
  obtain ⟨x, -, φ, hφ, hlim⟩ := hK.isSeqCompact hmem
  have hcauchy : CauchySeq (fun k ↦ l2UnitVec (φ k)) := hlim.cauchySeq
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hcauchy 1 one_pos
  have hdist_lt : dist (l2UnitVec (φ N)) (l2UnitVec (φ (N + 1))) < 1 :=
    hN N le_rfl (N + 1) (Nat.le_succ N)
  have hne : φ N ≠ φ (N + 1) := (hφ (Nat.lt_succ_self N)).ne
  have hinner_zero : @inner ℝ _ _ (l2UnitVec (φ N)) (l2UnitVec (φ (N + 1))) = 0 := by
    rw [(orthonormal_iff_ite.mp orthonormal_l2UnitVec) (φ N) (φ (N + 1))]
    simp [hne]
  have hdist_sq : dist (l2UnitVec (φ N)) (l2UnitVec (φ (N + 1))) ^ 2 = 2 := by
    rw [dist_eq_norm, norm_sub_sq_real, orthonormal_l2UnitVec.1 _, orthonormal_l2UnitVec.1 _,
      hinner_zero]
    ring
  nlinarith [dist_nonneg (x := l2UnitVec (φ N)) (y := l2UnitVec (φ (N + 1)))]

private lemma convexOn_univ_norm_sub_sq {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (x₀ : E) : ConvexOn ℝ univ (fun x : E ↦ ‖x - x₀‖ ^ 2) :=
  ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ by
    have hdecomp : a • x + b • y - x₀ = a • (x - x₀) + b • (y - x₀) := by
      calc a • x + b • y - x₀ = a • x + b • y - (a + b) • x₀ := by rw [hab, one_smul]
        _ = a • (x - x₀) + b • (y - x₀) := by rw [add_smul, smul_sub, smul_sub]; abel
    have htri : ‖a • x + b • y - x₀‖ ≤ a * ‖x - x₀‖ + b * ‖y - x₀‖ := by
      rw [hdecomp]
      exact (norm_add_le _ _).trans (by rw [norm_smul_of_nonneg ha, norm_smul_of_nonneg hb])
    have hsq := pow_le_pow_left₀ (norm_nonneg _) htri 2
    have hdiff : 0 ≤ a * b * (‖x - x₀‖ - ‖y - x₀‖) ^ 2 := by positivity
    dsimp only
    rw [smul_eq_mul, smul_eq_mul]
    nlinarith⟩

private lemma isCoercive_norm_sub_sq {E : Type*} [SeminormedAddCommGroup E] (x₀ : E) :
    IsCoercive (fun x : E ↦ ‖x - x₀‖ ^ 2) := by
  rw [isCoercive_iff]
  intro M
  refine ⟨‖x₀‖ + Real.sqrt (max M 0 + 1), fun x hx ↦ ?_⟩
  have hsqrt_pos : 0 < Real.sqrt (max M 0 + 1) := Real.sqrt_pos.mpr (by positivity)
  have hsub : Real.sqrt (max M 0 + 1) < ‖x - x₀‖ := by
    linarith [norm_sub_norm_le x x₀]
  have hsq : Real.sqrt (max M 0 + 1) ^ 2 < ‖x - x₀‖ ^ 2 := by
    nlinarith [sq_nonneg (‖x - x₀‖ - Real.sqrt (max M 0 + 1))]
  rw [Real.sq_sqrt (by positivity)] at hsq
  linarith [le_max_left M 0]

/-- Joint non-degenerate intended-domain witness on `ℓ²(ℕ; ℝ) = lp (fun _ : ℕ ↦ ℝ) 2`:
this space is an infinite-dimensional real Hilbert space whose closed unit ball `C₁` is not
compact, and `J x = ‖x - 2 e₀‖ ^ 2` satisfies all hypotheses of both
`Papers.arxiv_2301_13542.exists_minimizer_hilbert_bounded` (on `C₁ = closedBall 0 1`) and
`Papers.arxiv_2301_13542.exists_minimizer_hilbert_coercive` (on the unbounded closed convex
half-space `C₂ = {x | 3 ≤ x 0}`), attaining nontrivial positive minima `1` at nonzero boundary
points. -/
theorem exists_l2_bounded_and_coercive_minimizer_witness :
    let x₀ : lp (fun _ : ℕ ↦ ℝ) 2 := lp.single 2 0 (2 : ℝ)
    let J : lp (fun _ : ℕ ↦ ℝ) 2 → ℝ := fun x ↦ ‖x - x₀‖ ^ 2
    let C₁ : Set (lp (fun _ : ℕ ↦ ℝ) 2) := closedBall 0 1
    let C₂ : Set (lp (fun _ : ℕ ↦ ℝ) 2) := {x | (3 : ℝ) ≤ x 0}
    ¬ FiniteDimensional ℝ (lp (fun _ : ℕ ↦ ℝ) 2) ∧
      ¬ IsCompact C₁ ∧ ¬ IsBounded C₂ ∧
      LowerSemicontinuous J ∧ ConvexOn ℝ univ J ∧ IsCoercive J ∧
      (∃ y₁ ∈ C₁, IsMinOn J C₁ y₁ ∧ J y₁ = sInf (J '' C₁) ∧ y₁ ≠ 0 ∧ J y₁ = 1 ∧ J y₁ < J 0) ∧
      (∃ y₂ ∈ C₂, IsMinOn J C₂ y₂ ∧ J y₂ = sInf (J '' C₂) ∧ y₂ ≠ 0 ∧ J y₂ = 1) := by
  intro x₀ J C₁ C₂
  have hx₀_norm : ‖x₀‖ = 2 := by
    change ‖lp.single (E := fun _ : ℕ ↦ ℝ) 2 0 (2 : ℝ)‖ = 2
    rw [lp.norm_single two_pos, Real.norm_of_nonneg (by norm_num)]
  have hJ_cont : Continuous J := by
    dsimp [J]
    fun_prop
  have hJ_lsc : LowerSemicontinuous J := hJ_cont.lowerSemicontinuous
  have hJ_conv : ConvexOn ℝ univ J := convexOn_univ_norm_sub_sq x₀
  have hJ_coerc : IsCoercive J := isCoercive_norm_sub_sq x₀
  have hC₁_ne : C₁.Nonempty := ⟨0, mem_closedBall_self zero_le_one⟩
  have hC₁_closed : IsClosed C₁ := isClosed_closedBall
  have hC₁_bdd : IsBounded C₁ := isBounded_closedBall
  have hC₁_conv : Convex ℝ C₁ := convex_closedBall 0 1
  obtain ⟨y₁, hy₁C₁, hy₁_min, hy₁_inf⟩ := exists_minimizer_hilbert_bounded
    hC₁_ne hC₁_closed hC₁_bdd hC₁_conv hJ_lsc hJ_conv
  let z₁ : lp (fun _ : ℕ ↦ ℝ) 2 := lp.single 2 0 (1 : ℝ)
  have hz₁_mem : z₁ ∈ C₁ := by
    rw [mem_closedBall_zero_iff]
    change ‖lp.single (E := fun _ : ℕ ↦ ℝ) 2 0 (1 : ℝ)‖ ≤ 1
    rw [lp.norm_single two_pos, norm_one]
  have hz₁_val : J z₁ = 1 := by
    have hdiff : z₁ - x₀ = lp.single 2 0 (-1 : ℝ) := by
      simpa [z₁, x₀, lp.single_sub] using congrArg (lp.single (E := fun _ : ℕ ↦ ℝ) 2 0)
        (by norm_num : (1 : ℝ) - 2 = -1)
    dsimp [J]
    rw [hdiff, lp.norm_single two_pos, norm_neg, norm_one, one_pow]
  have hJ_zero : J 0 = 4 := by
    dsimp [J]
    rw [zero_sub, norm_neg, hx₀_norm]
    norm_num
  have hy₁_ge : 1 ≤ J y₁ := by
    have hy₁_norm : ‖y₁‖ ≤ 1 := mem_closedBall_zero_iff.mp hy₁C₁
    have h1 : 1 ≤ ‖y₁ - x₀‖ := by linarith [norm_sub_norm_le x₀ y₁, norm_sub_rev x₀ y₁]
    dsimp [J]
    nlinarith
  have hy₁_eq : J y₁ = 1 :=
    le_antisymm ((isMinOn_iff.mp hy₁_min z₁ hz₁_mem).trans_eq hz₁_val) hy₁_ge
  have hy₁_ne : y₁ ≠ 0 := fun h ↦ by rw [h, hJ_zero] at hy₁_eq; norm_num at hy₁_eq
  have hC₂_ne : C₂.Nonempty := ⟨lp.single 2 0 (3 : ℝ), by simp [C₂]⟩
  have heval_cont : Continuous fun x : lp (fun _ : ℕ ↦ ℝ) 2 ↦ x 0 :=
    continuous_iff_continuousAt.mpr fun x ↦ Metric.continuousAt_iff.mpr fun ε hε ↦ ⟨ε, hε,
      fun {y} hy ↦ (lp.norm_apply_le_norm (by norm_num) (y - x) 0).trans_lt (dist_eq_norm y x ▸ hy)⟩
  have hC₂_closed : IsClosed C₂ := isClosed_Ici.preimage heval_cont
  have hC₂_conv : Convex ℝ C₂ := fun x hx y hy a b ha hb hab ↦ by
    change (3 : ℝ) ≤ (a • x + b • y) 0
    rw [lp.coeFn_add, Pi.add_apply, lp.coeFn_smul, lp.coeFn_smul, Pi.smul_apply, Pi.smul_apply,
      smul_eq_mul, smul_eq_mul]
    have hx' : (3 : ℝ) ≤ x 0 := hx
    have hy' : (3 : ℝ) ≤ y 0 := hy
    nlinarith
  have hC₂_unbdd : ¬ IsBounded C₂ := fun hbdd ↦ by
    obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.mp hbdd
    set M : ℝ := max R 3 + 1
    have hmem : lp.single (E := fun _ : ℕ ↦ ℝ) 2 0 M ∈ C₂ := by
      change (3 : ℝ) ≤ lp.single (E := fun _ : ℕ ↦ ℝ) 2 0 M 0
      rw [lp.single_apply_self]
      linarith [le_max_right R 3]
    have hle := hR _ hmem
    rw [lp.norm_single two_pos, Real.norm_of_nonneg (by positivity)] at hle
    linarith [le_max_left R 3]
  obtain ⟨y₂, hy₂C₂, hy₂_min, hy₂_inf⟩ := exists_minimizer_hilbert_coercive
    hC₂_ne hC₂_closed hC₂_conv hJ_lsc hJ_conv hJ_coerc
  let z₂ : lp (fun _ : ℕ ↦ ℝ) 2 := lp.single 2 0 (3 : ℝ)
  have hz₂_mem : z₂ ∈ C₂ := by simp [C₂, z₂]
  have hz₂_val : J z₂ = 1 := by
    have hdiff : z₂ - x₀ = lp.single 2 0 (1 : ℝ) := by
      simpa [z₂, x₀, lp.single_sub] using congrArg (lp.single (E := fun _ : ℕ ↦ ℝ) 2 0)
        (by norm_num : (3 : ℝ) - 2 = 1)
    dsimp [J]
    rw [hdiff, lp.norm_single two_pos, norm_one, one_pow]
  have hy₂_ge : 1 ≤ J y₂ := by
    have hcoord : (1 : ℝ) ≤ y₂ 0 - x₀ 0 := by
      have hy₂' : (3 : ℝ) ≤ y₂ 0 := hy₂C₂
      have hx₀' : x₀ 0 = 2 := lp.single_apply_self (E := fun _ : ℕ ↦ ℝ) 2 0 (2 : ℝ)
      linarith
    have hnorm : (1 : ℝ) ≤ ‖y₂ - x₀‖ := hcoord.trans <|
      (le_abs_self _).trans <| by
        simpa only [Real.norm_eq_abs, lp.coeFn_sub, Pi.sub_apply] using
          lp.norm_apply_le_norm (by norm_num) (y₂ - x₀) 0
    dsimp [J]
    nlinarith
  have hy₂_eq : J y₂ = 1 :=
    le_antisymm ((isMinOn_iff.mp hy₂_min z₂ hz₂_mem).trans_eq hz₂_val) hy₂_ge
  have hy₂_ne : y₂ ≠ 0 := fun h ↦ by
    have hy₂0 : y₂ 0 = 0 := by simp [h]
    have hy₂3 : (3 : ℝ) ≤ y₂ 0 := hy₂C₂
    linarith
  refine ⟨not_finiteDimensional_l2_nat, not_isCompact_closedBall_l2_nat, hC₂_unbdd,
    hJ_lsc, hJ_conv, hJ_coerc,
    ⟨y₁, hy₁C₁, hy₁_min, hy₁_inf, hy₁_ne, hy₁_eq, by linarith⟩,
    ⟨y₂, hy₂C₂, hy₂_min, hy₂_inf, hy₂_ne, hy₂_eq⟩⟩

end Witnesses

end Papers.arxiv_2301_13542
