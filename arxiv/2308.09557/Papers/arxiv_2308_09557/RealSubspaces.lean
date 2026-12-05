module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rafał Filipów, Adam Kwela, "Spaces not
   distinguishing ideal pointwise and $\sigma$-uniform convergence", arXiv:2308.09557 (v1),
   https://arxiv.org/abs/2308.09557. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2308_09557.CardinalBounds
public import Papers.arxiv_2308_09557.VojtasRelations

import PaperLib.SetTheory.Descriptive.BaireCantorEmbedding
import Mathlib.Topology.Instances.CantorSet

/-!
# Section 8 of `arXiv:2308.09557v1`: Real Subspaces Distinguishing Convergence

This module formalizes Section 8.2--8.4 (`paper.tex:2302-2376`) of Rafał Filipów and Adam Kwela,
*Spaces not distinguishing ideal pointwise and $\sigma$-uniform convergence* (`arXiv:2308.09557v1`),
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Theorem 8.2** (`thm:subset-of-R-not-distinguishing-convergence`, `paper.tex:2302-2366`):
   realization of $\mathrm{non}(\mathcal{I}\text{-p}, \mathcal{I}\text{-}\sigma\text{-u})$,
   $\mathrm{non}(\mathcal{I}\text{-qn}, \mathcal{I}\text{-}\sigma\text{-u})$ (for non-countably
   generated $\mathcal{I}$), and $\mathrm{non}(\mathcal{I}\text{-p}, \mathcal{I}\text{-qn})$ by
   subspaces of Baire space $\omega^\omega$ and Cantor space $2^\omega$.
2. **Remark 8.3** (`paper.tex:2368-2372`): homeomorphic embeddings `toRealCantor` and
   `toRealBaire` into $\mathbb{R}$, invariance of `InConvClass` for ideal convergences under
   homeomorphisms and embeddings, and the resulting `Set ℝ` witnesses for Theorem 8.2(1)--(3).
3. **Remark 8.4** (`paper.tex:2374-2376`): continuum-size witnesses $\mathcal{D}_{\mathcal{I}}$
   and $\mathcal{C}_{\mathcal{I}}$ (`mk_dSet_eq_continuum`, `mk_cSet_eq_continuum`), their
   embedded `Set ℝ` counterparts, and the strict `< 𝔠` witness bound under
   $\mathfrak{b} < \mathfrak{c}$.
4. **Separation bridge**: clean real-subspace separation lemmas from strict cardinal inequalities
   between `bSigmaOne`, `bSubSOne`, and `addOmegaOne`.

## Main declarations

- `Papers.arxiv_2308_09557.exists_isVojtasUnbounded_of_vojtasB_lt_top`
- `Papers.arxiv_2308_09557.thm_baire_not_inConvClass_pointwise_sigmaUniform`,
  `Papers.arxiv_2308_09557.thm_cantor_not_inConvClass_quasiNormal_sigmaUniform`,
  `Papers.arxiv_2308_09557.thm_baire_not_inConvClass_pointwise_quasiNormal`
- `Papers.arxiv_2308_09557.toRealCantor`,
  `Papers.arxiv_2308_09557.isEmbedding_toRealCantor`,
  `Papers.arxiv_2308_09557.toRealBaire`,
  `Papers.arxiv_2308_09557.isEmbedding_toRealBaire`,
  `Papers.arxiv_2308_09557.inConvClass_congr_homeomorph_ideal`,
  `Papers.arxiv_2308_09557.inConvClass_image_iff_of_isEmbedding`
- `Papers.arxiv_2308_09557.rem_real_subspace_pointwise_sigmaUniform`,
  `Papers.arxiv_2308_09557.rem_real_subspace_quasiNormal_sigmaUniform`,
  `Papers.arxiv_2308_09557.rem_real_subspace_pointwise_quasiNormal`
- `Papers.arxiv_2308_09557.mk_dSet_eq_continuum`,
  `Papers.arxiv_2308_09557.mk_cSet_eq_continuum`,
  `Papers.arxiv_2308_09557.dSet_not_inConvClass_pointwise_sigmaUniform`,
  `Papers.arxiv_2308_09557.dSet_not_inConvClass_pointwise_quasiNormal`,
  `Papers.arxiv_2308_09557.cSet_not_inConvClass_quasiNormal_sigmaUniform`,
  `Papers.arxiv_2308_09557.rem_continuum_real_subspace_pointwise_sigmaUniform`,
  `Papers.arxiv_2308_09557.rem_continuum_real_subspace_quasiNormal_sigmaUniform`,
  `Papers.arxiv_2308_09557.rem_continuum_real_subspace_pointwise_quasiNormal`,
  `Papers.arxiv_2308_09557.rem_real_subspace_pointwise_sigmaUniform_lt_continuum`
- `Papers.arxiv_2308_09557.exists_real_subspace_separating_pointwise_sigmaUniform`,
  `Papers.arxiv_2308_09557.exists_real_subspace_separating_pointwise_quasiNormal`,
  `Papers.arxiv_2308_09557.exists_real_subspace_separating_quasiNormal_sigmaUniform`

## Source correspondence

`paper.tex` (`arXiv:2308.09557v1`), Section 8
(`paper.tex:2302-2376`): Theorem 8.2,
Remark 8.3, and Remark 8.4.
-/

public section

universe u v

namespace Papers.arxiv_2308_09557

open Filter Function Order Set
open scoped Cardinal Topology

/-! ### 1. Vojtáš Witness Extraction and Theorem 8.2 (`paper.tex:2302-2366`) -/

section Theorem82

private lemma coe_sInf_eq_sInf_image {S₀ : Set Cardinal.{u}} (hne : S₀.Nonempty) :
    ((sInf S₀ : Cardinal.{u}) : WithTop Cardinal.{u}) =
      sInf ((fun c : Cardinal.{u} ↦ (c : WithTop Cardinal.{u})) '' S₀) :=
  le_antisymm
    (le_sInf fun _ ⟨_, hc, h⟩ ↦ h ▸ WithTop.coe_le_coe.mpr (csInf_le (OrderBot.bddBelow S₀) hc))
    (sInf_le ⟨sInf S₀, csInf_mem hne, rfl⟩)

/-- If `vojtasB R < ⊤`, then there exists an `R`-unbounded subset `B ⊆ R.dom` whose cardinality
realizes `vojtasB R`. -/
theorem exists_isVojtasUnbounded_of_vojtasB_lt_top {α β : Type u} {R : VojtasRel α β}
    (hR : vojtasB R < ⊤) :
    ∃ B : Set α, IsVojtasUnbounded R B ∧ (#B : WithTop Cardinal.{u}) = vojtasB R := by
  let S₀ : Set Cardinal.{u} := {#B | (B : Set α) (_ : IsVojtasUnbounded R B)}
  have himg : {(#B : WithTop Cardinal.{u}) | (B : Set α) (_ : IsVojtasUnbounded R B)} =
      (fun c : Cardinal.{u} ↦ (c : WithTop Cardinal.{u})) '' S₀ := by
    ext x
    simp [S₀]
  rw [vojtasB_def, himg] at hR ⊢
  have hne : S₀.Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    rw [hemp, Set.image_empty, sInf_empty] at hR
    exact lt_irrefl _ hR
  obtain ⟨B, hBunb, hBcard⟩ := csInf_mem hne
  refine ⟨B, hBunb, ?_⟩
  rw [← coe_sInf_eq_sInf_image hne, WithTop.coe_eq_coe]
  exact hBcard

private lemma isVojtasUnbounded_dom_of_vojtasB_lt_top {α β : Type u} {R : VojtasRel α β}
    (hR : vojtasB R < ⊤) : IsVojtasUnbounded R R.dom := by
  obtain ⟨B, hBunb, _⟩ := exists_isVojtasUnbounded_of_vojtasB_lt_top hR
  rw [isVojtasUnbounded_iff] at hBunb ⊢
  exact ⟨Subset.rfl, fun y hy ↦
    let ⟨x, hxB, hnot⟩ := hBunb.2 y hy
    ⟨x, hBunb.1 hxB, hnot⟩⟩

private lemma continuous_seqRestrict {Y : Type*} [TopologicalSpace Y]
    {f : ℕ → Y → ℝ} (hf : ∀ n, Continuous (f n)) (X : Set Y) (n : ℕ) :
    Continuous (seqRestrict f X n) := by
  have heq : seqRestrict f X n = (f n) ∘ Subtype.val := by
    ext x
    exact seqRestrict_apply f X n x
  rw [heq]
  exact (hf n).comp continuous_subtype_val

/-- Any set `X` unbounded in `succeqRel ℕ` restricted to `dSet I × dSet I` distinguishes
`I`-pointwise and `I`-$\sigma$-uniform convergence (`paper.tex:2335-2337`). -/
theorem not_inConvClass_pointwise_sigmaUniform_of_isVojtasUnbounded
    {I : Order.Ideal (Set ℕ)} {X : Set (ℕ → ℕ)}
    (hX : IsVojtasUnbounded ((succeqRel ℕ).restrict (dSet I) (dSet I)) X) [I.IsFree] :
    ¬ InConvClass X (TendstoIdealPointwise I) (TendstoIdealSigmaUniform I) := by
  have hXsub : X ⊆ dSet I := by
    simpa [VojtasRel.restrict_dom, succeqRel_dom] using (isVojtasUnbounded_iff.mp hX).1
  intro hconv
  have hpt : TendstoIdealPointwise I (seqRestrict baireRecip X) := by
    rw [tendstoIdealPointwise_iff]
    intro x ε hε
    simpa [seqRestrict_apply] using
      idealTendstoZero_iff.mp ((lem_baireRecip_pointwise_iff I x.1).mpr (hXsub x.2)) ε hε
  have hsu : TendstoIdealSigmaUniform I (seqRestrict baireRecip X) :=
    ((inConvClass_iff.mp hconv).2 (seqRestrict baireRecip X)
      (continuous_seqRestrict continuous_baireRecip X)).mp hpt
  have hbd : IsVojtasBounded ((succeqRel ℕ).restrict (dSet I) (dSet I)) X :=
    (lem_baireRecip_sigmaUniform_iff I I hXsub).mp hsu
  exact ((isVojtasBounded_iff_not_isVojtasUnbounded
    (by simpa [VojtasRel.restrict_dom, succeqRel_dom] using hXsub)).mp hbd) hX

/-- Any set `X` unbounded in `leOmegaRel ℕ` restricted to `cSet I × cSetSeq I` distinguishes
`I`-quasi-normal and `I`-$\sigma$-uniform convergence (`paper.tex:2350-2352`). -/
theorem not_inConvClass_quasiNormal_sigmaUniform_of_isVojtasUnbounded
    {I : Order.Ideal (Set ℕ)} {X : Set (ℕ → Bool)}
    (hX : IsVojtasUnbounded ((leOmegaRel ℕ).restrict (cSet I) (cSetSeq I)) X) [I.IsFree] :
    ¬ InConvClass X (TendstoIdealQuasiNormal I) (TendstoIdealSigmaUniform I) := by
  have hXsub : X ⊆ cSet I := by
    simpa [VojtasRel.restrict_dom, leOmegaRel_dom] using (isVojtasUnbounded_iff.mp hX).1
  intro hconv
  have hqn : TendstoIdealQuasiNormal I (seqRestrict cantorCoord X) :=
    (lem_cantorCoord_quasiNormal_iff I X).mpr hXsub
  have hsu : TendstoIdealSigmaUniform I (seqRestrict cantorCoord X) :=
    ((inConvClass_iff.mp hconv).2 (seqRestrict cantorCoord X)
      (continuous_seqRestrict continuous_cantorCoord X)).mp hqn
  have hbd : IsVojtasBounded ((leOmegaRel ℕ).restrict (cSet I) (cSetSeq I)) X :=
    (lem_cantorCoord_sigmaUniform_iff I I hXsub).mp hsu
  exact ((isVojtasBounded_iff_not_isVojtasUnbounded
    (by simpa [VojtasRel.restrict_dom, leOmegaRel_dom] using hXsub)).mp hbd) hX

/-- Any set `X` unbounded in `geIdealRel I` restricted to `dSet I × dSet I` distinguishes
`I`-pointwise and `I`-quasi-normal convergence (`paper.tex:2363-2365`). -/
theorem not_inConvClass_pointwise_quasiNormal_of_isVojtasUnbounded
    {I : Order.Ideal (Set ℕ)} {X : Set (ℕ → ℕ)}
    (hX : IsVojtasUnbounded ((geIdealRel I).restrict (dSet I) (dSet I)) X) :
    ¬ InConvClass X (TendstoIdealPointwise I) (TendstoIdealQuasiNormal I) := by
  have hXsub : X ⊆ dSet I := by
    simpa [VojtasRel.restrict_dom, geIdealRel_dom] using (isVojtasUnbounded_iff.mp hX).1
  intro hconv
  have hpt : TendstoIdealPointwise I (seqRestrict baireRecip X) := by
    rw [tendstoIdealPointwise_iff]
    intro x ε hε
    simpa [seqRestrict_apply] using
      idealTendstoZero_iff.mp ((lem_baireRecip_pointwise_iff' I x.1).mpr (hXsub x.2)) ε hε
  have hqn : TendstoIdealQuasiNormal I (seqRestrict baireRecip X) :=
    ((inConvClass_iff.mp hconv).2 (seqRestrict baireRecip X)
      (continuous_seqRestrict continuous_baireRecip X)).mp hpt
  have hbd : IsVojtasBounded ((geIdealRel I).restrict (dSet I) (dSet I)) X :=
    (lem_baireRecip_quasiNormal_iff I I hXsub).mp hqn
  exact ((isVojtasBounded_iff_not_isVojtasUnbounded
    (by simpa [VojtasRel.restrict_dom, geIdealRel_dom] using hXsub)).mp hbd) hX

/-- **Theorem 8.2(1)** (`thm:subset-of-R-not-distinguishing-convergence`, `paper.tex:2308-2311,
2327-2337`): for every free ideal $\mathcal{I}$ on $\mathbb{N}$, there exists a subspace
$X \subseteq \omega^\omega$ with $|X| = \mathrm{non}(\mathcal{I}\text{-p},
\mathcal{I}\text{-}\sigma\text{-u})$ and $X \notin (\mathcal{I}\text{-p},
\mathcal{I}\text{-}\sigma\text{-u})$. -/
theorem thm_baire_not_inConvClass_pointwise_sigmaUniform (I : Order.Ideal (Set ℕ)) [I.IsFree] :
    ∃ X : Set (ℕ → ℕ),
      (#X : WithTop Cardinal.{0}) =
        nonConv (TendstoIdealPointwise I) (TendstoIdealSigmaUniform I) ∧
      ¬ InConvClass X (TendstoIdealPointwise I) (TendstoIdealSigmaUniform I) := by
  have hlt_top : vojtasB ((succeqRel ℕ).restrict (dSet I) (dSet I)) < ⊤ := by
    rw [← thm_bSigma_eq_vojtasB I I, ← bSigmaOne_def]
    exact (cor_bounds_for_bSigmaOne I).2.2.trans_lt (WithTop.coe_lt_top _)
  obtain ⟨X, hXunb, hXcard⟩ := exists_isVojtasUnbounded_of_vojtasB_lt_top hlt_top
  refine ⟨X, ?_, not_inConvClass_pointwise_sigmaUniform_of_isVojtasUnbounded hXunb⟩
  rw [hXcard, ← thm_bSigma_eq_vojtasB I I, ← bSigmaOne_def,
    cor_nonConv_pointwise_sigmaUniform_eq_bSigmaOne I]

/-- **Theorem 8.2(2)** (`thm:subset-of-R-not-distinguishing-convergence`, `paper.tex:2313-2316,
2339-2352`): for every free non-countably-generated ideal $\mathcal{I}$ on $\mathbb{N}$, there
exists a subspace $X \subseteq 2^\omega$ with $|X| = \mathrm{non}(\mathcal{I}\text{-qn},
\mathcal{I}\text{-}\sigma\text{-u})$ and $X \notin (\mathcal{I}\text{-qn},
\mathcal{I}\text{-}\sigma\text{-u})$. -/
theorem thm_cantor_not_inConvClass_quasiNormal_sigmaUniform
    (I : Order.Ideal (Set ℕ)) [I.IsFree] (hncg : ¬ I.IsCountablyGenerated) :
    ∃ X : Set (ℕ → Bool),
      (#X : WithTop Cardinal.{0}) =
        nonConv (TendstoIdealQuasiNormal I) (TendstoIdealSigmaUniform I) ∧
      ¬ InConvClass X (TendstoIdealQuasiNormal I) (TendstoIdealSigmaUniform I) := by
  have hlt_top : vojtasB ((leOmegaRel ℕ).restrict (cSet I) (cSetSeq I)) < ⊤ := by
    rw [← thm_addOmega_eq_vojtasB I I, ← addOmegaOne_def]
    exact (addOmegaOne_lt_top_iff_not_isCountablyGenerated I).mpr hncg
  obtain ⟨X, hXunb, hXcard⟩ := exists_isVojtasUnbounded_of_vojtasB_lt_top hlt_top
  refine ⟨X, ?_, not_inConvClass_quasiNormal_sigmaUniform_of_isVojtasUnbounded hXunb⟩
  rw [hXcard, ← thm_addOmega_eq_vojtasB I I, ← addOmegaOne_def,
    cor_nonConv_quasiNormal_sigmaUniform_eq_addOmegaOne I]

/-- **Theorem 8.2(3)** (`thm:subset-of-R-not-distinguishing-convergence`, `paper.tex:2318-2321,
2354-2365`): for every free ideal $\mathcal{I}$ on $\mathbb{N}$, there exists a subspace
$X \subseteq \omega^\omega$ with $|X| = \mathrm{non}(\mathcal{I}\text{-p}, \mathcal{I}\text{-qn})$
and $X \notin (\mathcal{I}\text{-p}, \mathcal{I}\text{-qn})$. -/
theorem thm_baire_not_inConvClass_pointwise_quasiNormal (I : Order.Ideal (Set ℕ)) [I.IsFree] :
    ∃ X : Set (ℕ → ℕ),
      (#X : WithTop Cardinal.{0}) =
        nonConv (TendstoIdealPointwise I) (TendstoIdealQuasiNormal I) ∧
      ¬ InConvClass X (TendstoIdealPointwise I) (TendstoIdealQuasiNormal I) := by
  have hlt_top : vojtasB ((geIdealRel I).restrict (dSet I) (dSet I)) < ⊤ := by
    rw [← thm_bSubS_eq_vojtasB_ge I I I, ← bSubSOne_def]
    exact (bSubSOne_le_continuum I).trans_lt (WithTop.coe_lt_top _)
  obtain ⟨X, hXunb, hXcard⟩ := exists_isVojtasUnbounded_of_vojtasB_lt_top hlt_top
  refine ⟨X, ?_, not_inConvClass_pointwise_quasiNormal_of_isVojtasUnbounded hXunb⟩
  rw [hXcard, ← thm_bSubS_eq_vojtasB_ge I I I, ← bSubSOne_def,
    cor_nonConv_pointwise_quasiNormal_eq_bSubSOne I]

end Theorem82

/-! ### 2. Remark 8.3: Embeddings into $\mathbb{R}$ (`paper.tex:2368-2372`) -/

section Remark83

private lemma tendstoIdealPointwise_comp_equiv {ι : Type*} {X : Type u} {Y : Type v}
    (e : X ≃ Y) (I : Order.Ideal (Set ι)) (g : ι → Y → ℝ) :
    TendstoIdealPointwise I (fun i x ↦ g i (e x)) ↔ TendstoIdealPointwise I g := by
  simp only [tendstoIdealPointwise_iff]
  exact ⟨fun h y ↦ by simpa using h (e.symm y), fun h x ↦ h (e x)⟩

private lemma tendstoIdealQuasiNormal_comp_equiv {ι : Type*} {X : Type u} {Y : Type v}
    (e : X ≃ Y) (I : Order.Ideal (Set ι)) (g : ι → Y → ℝ) :
    TendstoIdealQuasiNormal I (fun i x ↦ g i (e x)) ↔ TendstoIdealQuasiNormal I g := by
  simp only [tendstoIdealQuasiNormal_iff]
  exact exists_congr fun ε ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦
    ⟨fun h y ↦ by simpa using h (e.symm y), fun h x ↦ h (e x)⟩

private lemma tendstoIdealSigmaUniform_comp_equiv {ι : Type*} {X : Type u} {Y : Type v}
    (e : X ≃ Y) (I : Order.Ideal (Set ι)) (g : ι → Y → ℝ) :
    TendstoIdealSigmaUniform I (fun i x ↦ g i (e x)) ↔ TendstoIdealSigmaUniform I g := by
  simp only [tendstoIdealSigmaUniform_iff]
  constructor
  · rintro ⟨Xk, hcov, hunif⟩
    refine ⟨fun k ↦ e '' Xk k, ?_, fun k ε hε ↦ ?_⟩
    · ext y
      simp only [mem_iUnion, mem_image, mem_univ, iff_true]
      obtain ⟨k, hk⟩ := mem_iUnion.mp (hcov ▸ mem_univ (e.symm y))
      exact ⟨k, e.symm y, hk, e.apply_symm_apply y⟩
    · convert hunif k ε hε using 1
      ext i
      simp only [mem_ofPred_eq]
      constructor
      · rintro ⟨y, ⟨x, hx, rfl⟩, hge⟩
        exact ⟨x, hx, hge⟩
      · rintro ⟨x, hx, hge⟩
        exact ⟨e x, ⟨x, hx, rfl⟩, hge⟩
  · rintro ⟨Yk, hcov, hunif⟩
    refine ⟨fun k ↦ e ⁻¹' Yk k, ?_, fun k ε hε ↦ ?_⟩
    · ext x
      simp only [mem_iUnion, mem_preimage, mem_univ, iff_true]
      exact mem_iUnion.mp (hcov ▸ mem_univ (e x))
    · convert hunif k ε hε using 1
      ext i
      simp only [mem_ofPred_eq, mem_preimage]
      constructor
      · rintro ⟨x, hx, hge⟩
        exact ⟨e x, hx, hge⟩
      · rintro ⟨y, hy, hge⟩
        exact ⟨e.symm y, by simpa using hy, by simpa using hge⟩

/-- Homeomorphism invariance of `InConvClass` across all three ideal convergence pairs
`(I-p, J-σ-u)`, `(I-qn, J-σ-u)`, and `(I-p, J-qn)`. -/
theorem inConvClass_congr_homeomorph_ideal {ι : Type*} {X : Type u} {Y : Type v}
    [TopologicalSpace X] [TopologicalSpace Y] (e : X ≃ₜ Y) (I J : Order.Ideal (Set ι)) :
    (InConvClass X (TendstoIdealPointwise I) (TendstoIdealSigmaUniform J) ↔
      InConvClass Y (TendstoIdealPointwise I) (TendstoIdealSigmaUniform J)) ∧
    (InConvClass X (TendstoIdealQuasiNormal I) (TendstoIdealSigmaUniform J) ↔
      InConvClass Y (TendstoIdealQuasiNormal I) (TendstoIdealSigmaUniform J)) ∧
    (InConvClass X (TendstoIdealPointwise I) (TendstoIdealQuasiNormal J) ↔
      InConvClass Y (TendstoIdealPointwise I) (TendstoIdealQuasiNormal J)) :=
  ⟨InConvClass.congr_homeomorph e
      (tendstoIdealPointwise_comp_equiv e.toEquiv I)
      (tendstoIdealSigmaUniform_comp_equiv e.toEquiv J),
   InConvClass.congr_homeomorph e
      (tendstoIdealQuasiNormal_comp_equiv e.toEquiv I)
      (tendstoIdealSigmaUniform_comp_equiv e.toEquiv J),
   InConvClass.congr_homeomorph e
      (tendstoIdealPointwise_comp_equiv e.toEquiv I)
      (tendstoIdealQuasiNormal_comp_equiv e.toEquiv J)⟩

/-- Preservation of `InConvClass` for ideal convergences under images of topological embeddings. -/
theorem inConvClass_image_iff_of_isEmbedding {ι : Type*} {Y : Type u} {Z : Type v}
    [TopologicalSpace Y] [TopologicalSpace Z] {φ : Y → Z} (hφ : Topology.IsEmbedding φ)
    (X : Set Y) (I J : Order.Ideal (Set ι)) :
    (InConvClass (φ '' X) (TendstoIdealPointwise I) (TendstoIdealSigmaUniform J) ↔
      InConvClass X (TendstoIdealPointwise I) (TendstoIdealSigmaUniform J)) ∧
    (InConvClass (φ '' X) (TendstoIdealQuasiNormal I) (TendstoIdealSigmaUniform J) ↔
      InConvClass X (TendstoIdealQuasiNormal I) (TendstoIdealSigmaUniform J)) ∧
    (InConvClass (φ '' X) (TendstoIdealPointwise I) (TendstoIdealQuasiNormal J) ↔
      InConvClass X (TendstoIdealPointwise I) (TendstoIdealQuasiNormal J)) := by
  have h := inConvClass_congr_homeomorph_ideal (hφ.homeomorphImage X) I J
  exact ⟨h.1.symm, h.2.1.symm, h.2.2.symm⟩

/-- Canonical topological embedding of Cantor space `ℕ → Bool` onto the ternary Cantor set
in `ℝ` (`paper.tex:2370-2371`). -/
noncomputable def toRealCantor (x : ℕ → Bool) : ℝ :=
  (cantorSetHomeomorphNatToBool.symm x : ℝ)

/-- `toRealCantor` is a topological embedding of `ℕ → Bool` into `ℝ`. -/
theorem isEmbedding_toRealCantor : Topology.IsEmbedding toRealCantor :=
  Topology.IsEmbedding.subtypeVal.comp cantorSetHomeomorphNatToBool.symm.isEmbedding

/-- Canonical topological embedding of Baire space `ℕ → ℕ` into `ℝ` via `baireToCantor` and
`toRealCantor` (`paper.tex:2369-2371`). -/
noncomputable def toRealBaire (x : ℕ → ℕ) : ℝ :=
  toRealCantor (Descriptive.baireToCantor x)

/-- `toRealBaire` is a topological embedding of `ℕ → ℕ` into `ℝ`. -/
theorem isEmbedding_toRealBaire : Topology.IsEmbedding toRealBaire :=
  isEmbedding_toRealCantor.comp Descriptive.isEmbedding_baireToCantor

/-- **Remark 8.3(1)** (`paper.tex:2368-2372`): realization of Theorem 8.2(1) by a subspace
`X : Set ℝ`. -/
theorem rem_real_subspace_pointwise_sigmaUniform (I : Order.Ideal (Set ℕ)) [I.IsFree] :
    ∃ X : Set ℝ,
      (#X : WithTop Cardinal.{0}) =
        nonConv (TendstoIdealPointwise I) (TendstoIdealSigmaUniform I) ∧
      ¬ InConvClass X (TendstoIdealPointwise I) (TendstoIdealSigmaUniform I) := by
  obtain ⟨Y, hYcard, hYnot⟩ := thm_baire_not_inConvClass_pointwise_sigmaUniform I
  refine ⟨toRealBaire '' Y, ?_, ?_⟩
  · simpa [Cardinal.mk_image_eq isEmbedding_toRealBaire.injective] using hYcard
  · exact (inConvClass_image_iff_of_isEmbedding isEmbedding_toRealBaire Y I I).1.not.mpr hYnot

/-- **Remark 8.3(2)** (`paper.tex:2368-2372`): realization of Theorem 8.2(2) by a subspace
`X : Set ℝ` when `I` is not countably generated. -/
theorem rem_real_subspace_quasiNormal_sigmaUniform
    (I : Order.Ideal (Set ℕ)) [I.IsFree] (hncg : ¬ I.IsCountablyGenerated) :
    ∃ X : Set ℝ,
      (#X : WithTop Cardinal.{0}) =
        nonConv (TendstoIdealQuasiNormal I) (TendstoIdealSigmaUniform I) ∧
      ¬ InConvClass X (TendstoIdealQuasiNormal I) (TendstoIdealSigmaUniform I) := by
  obtain ⟨Y, hYcard, hYnot⟩ := thm_cantor_not_inConvClass_quasiNormal_sigmaUniform I hncg
  refine ⟨toRealCantor '' Y, ?_, ?_⟩
  · simpa [Cardinal.mk_image_eq isEmbedding_toRealCantor.injective] using hYcard
  · exact (inConvClass_image_iff_of_isEmbedding isEmbedding_toRealCantor Y I I).2.1.not.mpr hYnot

/-- **Remark 8.3(3)** (`paper.tex:2368-2372`): realization of Theorem 8.2(3) by a subspace
`X : Set ℝ`. -/
theorem rem_real_subspace_pointwise_quasiNormal (I : Order.Ideal (Set ℕ)) [I.IsFree] :
    ∃ X : Set ℝ,
      (#X : WithTop Cardinal.{0}) =
        nonConv (TendstoIdealPointwise I) (TendstoIdealQuasiNormal I) ∧
      ¬ InConvClass X (TendstoIdealPointwise I) (TendstoIdealQuasiNormal I) := by
  obtain ⟨Y, hYcard, hYnot⟩ := thm_baire_not_inConvClass_pointwise_quasiNormal I
  refine ⟨toRealBaire '' Y, ?_, ?_⟩
  · simpa [Cardinal.mk_image_eq isEmbedding_toRealBaire.injective] using hYcard
  · exact (inConvClass_image_iff_of_isEmbedding isEmbedding_toRealBaire Y I I).2.2.not.mpr hYnot

end Remark83

/-! ### 3. Remark 8.4: Continuum-Size Witnesses and $\mathfrak{b} < \mathfrak{c}$
(`paper.tex:2374-2376`) -/

section Remark84

private lemma mk_nat_arrow_bool_eq_continuum :
    #(ℕ → Bool) = Cardinal.continuum.{0} := by
  rw [Cardinal.mk_arrow, Cardinal.lift_id, Cardinal.lift_id, Cardinal.mk_bool,
    Cardinal.mk_denumerable ℕ, Cardinal.two_power_aleph0]

private lemma mk_nat_arrow_nat_eq_continuum :
    #(ℕ → ℕ) = Cardinal.continuum.{0} := by
  rw [Cardinal.mk_arrow, Cardinal.lift_id, Cardinal.mk_denumerable ℕ,
    Cardinal.power_self_eq (le_refl Cardinal.aleph0), Cardinal.two_power_aleph0]

/-- For every free ideal $\mathcal{I}$ on $\mathbb{N}$, $|\mathcal{D}_{\mathcal{I}}| =
\mathfrak{c}$ (`paper.tex:2375`). -/
theorem mk_dSet_eq_continuum (I : Order.Ideal (Set ℕ)) [hI : I.IsFree] :
    #(dSet I) = Cardinal.continuum.{0} := by
  refine le_antisymm ?_ ?_
  · exact (Cardinal.mk_set_le (dSet I)).trans_eq mk_nat_arrow_nat_eq_continuum
  · let φ : (ℕ → Bool) → (ℕ → ℕ) := fun b n ↦ 2 * n + if b n then 1 else 0
    have hφ_coord_inj : ∀ b : ℕ → Bool, Function.Injective (φ b) := by
      intro b m n hmn
      dsimp only [φ] at hmn
      cases bm : b m <;> cases bn : b n <;> simp only [bm, bn, ↓reduceIte,
        Bool.false_eq_true] at hmn <;> omega
    have hφ_mem : ∀ b : ℕ → Bool, φ b ∈ dSet I := by
      intro b
      rw [mem_dSet_iff]
      intro k
      refine hI.finite_mem (Set.Subsingleton.finite fun m hm n hn ↦ ?_)
      simp only [mem_preimage, mem_singleton_iff] at hm hn
      exact hφ_coord_inj b (hm.trans hn.symm)
    have hφ_inj : Function.Injective fun b : ℕ → Bool ↦ (⟨φ b, hφ_mem b⟩ : dSet I) := by
      intro b₁ b₂ hb
      ext n
      have hcoord := congrFun (congrArg Subtype.val hb) n
      dsimp only [φ] at hcoord
      cases h1 : b₁ n <;> cases h2 : b₂ n <;> simp only [h1, h2, ↓reduceIte,
        Bool.false_eq_true] at hcoord ⊢ <;> omega
    exact mk_nat_arrow_bool_eq_continuum.symm.trans_le (Cardinal.mk_le_of_injective hφ_inj)

private lemma exists_infinite_mem_of_not_isCountablyGenerated {I : Order.Ideal (Set ℕ)}
    (hncg : ¬ I.IsCountablyGenerated) : ∃ A ∈ I, A.Infinite := by
  by_contra hnone
  push Not at hnone
  have hfin : ∀ A ∈ I, A.Finite := hnone
  let f : ↥(I : Set (Set ℕ)) → Finset ℕ := fun A ↦ (hfin A.1 A.2).toFinset
  have hf_inj : Function.Injective f := by
    intro A B hab
    ext n
    have hmem := Finset.ext_iff.mp hab n
    simpa [f, Set.Finite.mem_toFinset] using hmem
  have hcount : (I : Set (Set ℕ)).Countable :=
    Set.countable_coe_iff.mp (Function.Injective.countable hf_inj)
  exact hncg (Order.Ideal.isCountablyGenerated_iff.mpr
    ⟨(I : Set (Set ℕ)), hcount, Subset.rfl, fun A hA ↦ ⟨A, hA, Subset.rfl⟩⟩)

/-- For every non-countably-generated ideal $\mathcal{I}$ on $\mathbb{N}$,
$|\mathcal{C}_{\mathcal{I}}| = \mathfrak{c}$ (`paper.tex:2375-2376`). -/
theorem mk_cSet_eq_continuum {I : Order.Ideal (Set ℕ)} (hncg : ¬ I.IsCountablyGenerated) :
    #(cSet I) = Cardinal.continuum.{0} := by
  classical
  refine le_antisymm ?_ ?_
  · exact (Cardinal.mk_set_le (cSet I)).trans_eq mk_nat_arrow_bool_eq_continuum
  · obtain ⟨A, hAI, hAinf⟩ := exists_infinite_mem_of_not_isCountablyGenerated hncg
    let e : ℕ ↪ ℕ := (Set.Infinite.natEmbedding A hAinf).trans (Function.Embedding.subtype _)
    let ψ : (ℕ → Bool) → (ℕ → Bool) :=
      fun b n ↦ if h : ∃ k : ℕ, e k = n then b h.choose else false
    have hψ_eval : ∀ (b : ℕ → Bool) (k : ℕ), ψ b (e k) = b k := by
      intro b k
      have hex : ∃ j : ℕ, e j = e k := ⟨k, rfl⟩
      dsimp only [ψ]
      rw [dite_eq_left hex, e.injective hex.choose_spec]
    have hψ_mem : ∀ b : ℕ → Bool, ψ b ∈ cSet I := by
      intro b
      rw [mem_cSet_iff]
      refine I.lower ?_ hAI
      intro n hn
      change ψ b n = true at hn
      by_cases hex : ∃ k : ℕ, e k = n
      · obtain ⟨k, rfl⟩ := hex
        exact (Set.Infinite.natEmbedding A hAinf k).2
      · exfalso
        dsimp only [ψ] at hn
        rw [dite_eq_right hex] at hn
        exact Bool.false_ne_true hn
    have hψ_inj : Function.Injective fun b : ℕ → Bool ↦ (⟨ψ b, hψ_mem b⟩ : cSet I) := by
      intro b₁ b₂ hb
      ext k
      have hcoord := congrFun (congrArg Subtype.val hb) (e k)
      dsimp only at hcoord
      rwa [hψ_eval, hψ_eval] at hcoord
    exact mk_nat_arrow_bool_eq_continuum.symm.trans_le (Cardinal.mk_le_of_injective hψ_inj)

/-- The full domain $\mathcal{D}_{\mathcal{I}} \subseteq \omega^\omega$ distinguishes
`I`-pointwise and `I`-$\sigma$-uniform convergence (`paper.tex:2375`). -/
theorem dSet_not_inConvClass_pointwise_sigmaUniform (I : Order.Ideal (Set ℕ)) [I.IsFree] :
    ¬ InConvClass (dSet I) (TendstoIdealPointwise I) (TendstoIdealSigmaUniform I) := by
  have hlt_top : vojtasB ((succeqRel ℕ).restrict (dSet I) (dSet I)) < ⊤ := by
    rw [← thm_bSigma_eq_vojtasB I I, ← bSigmaOne_def]
    exact (cor_bounds_for_bSigmaOne I).2.2.trans_lt (WithTop.coe_lt_top _)
  have hdom := isVojtasUnbounded_dom_of_vojtasB_lt_top hlt_top
  simp only [VojtasRel.restrict_dom, succeqRel_dom, univ_inter] at hdom
  exact not_inConvClass_pointwise_sigmaUniform_of_isVojtasUnbounded hdom

/-- The full domain $\mathcal{D}_{\mathcal{I}} \subseteq \omega^\omega$ distinguishes
`I`-pointwise and `I`-quasi-normal convergence (`paper.tex:2376`). -/
theorem dSet_not_inConvClass_pointwise_quasiNormal (I : Order.Ideal (Set ℕ)) [I.IsFree] :
    ¬ InConvClass (dSet I) (TendstoIdealPointwise I) (TendstoIdealQuasiNormal I) := by
  have hlt_top : vojtasB ((geIdealRel I).restrict (dSet I) (dSet I)) < ⊤ := by
    rw [← thm_bSubS_eq_vojtasB_ge I I I, ← bSubSOne_def]
    exact (bSubSOne_le_continuum I).trans_lt (WithTop.coe_lt_top _)
  have hdom := isVojtasUnbounded_dom_of_vojtasB_lt_top hlt_top
  simp only [VojtasRel.restrict_dom, geIdealRel_dom, univ_inter] at hdom
  exact not_inConvClass_pointwise_quasiNormal_of_isVojtasUnbounded hdom

/-- For every free non-countably-generated ideal $\mathcal{I}$, the full domain
$\mathcal{C}_{\mathcal{I}} \subseteq 2^\omega$ distinguishes `I`-quasi-normal and
`I`-$\sigma$-uniform convergence (`paper.tex:2376`). -/
theorem cSet_not_inConvClass_quasiNormal_sigmaUniform
    (I : Order.Ideal (Set ℕ)) [I.IsFree] (hncg : ¬ I.IsCountablyGenerated) :
    ¬ InConvClass (cSet I) (TendstoIdealQuasiNormal I) (TendstoIdealSigmaUniform I) := by
  have hlt_top : vojtasB ((leOmegaRel ℕ).restrict (cSet I) (cSetSeq I)) < ⊤ := by
    rw [← thm_addOmega_eq_vojtasB I I, ← addOmegaOne_def]
    exact (addOmegaOne_lt_top_iff_not_isCountablyGenerated I).mpr hncg
  have hdom := isVojtasUnbounded_dom_of_vojtasB_lt_top hlt_top
  simp only [VojtasRel.restrict_dom, leOmegaRel_dom, univ_inter] at hdom
  exact not_inConvClass_quasiNormal_sigmaUniform_of_isVojtasUnbounded hdom

/-- **Remark 8.4(1)** (`paper.tex:2375`): `toRealBaire '' dSet I : Set ℝ` has cardinality
`continuum` and distinguishes `I`-pointwise and `I`-$\sigma$-uniform convergence. -/
theorem rem_continuum_real_subspace_pointwise_sigmaUniform (I : Order.Ideal (Set ℕ)) [I.IsFree] :
    ∃ X : Set ℝ, #X = Cardinal.continuum.{0} ∧
      ¬ InConvClass X (TendstoIdealPointwise I) (TendstoIdealSigmaUniform I) := by
  refine ⟨toRealBaire '' dSet I, ?_, ?_⟩
  · rw [Cardinal.mk_image_eq isEmbedding_toRealBaire.injective, mk_dSet_eq_continuum I]
  · exact (inConvClass_image_iff_of_isEmbedding isEmbedding_toRealBaire (dSet I) I I).1.not.mpr
      (dSet_not_inConvClass_pointwise_sigmaUniform I)

/-- **Remark 8.4(2)** (`paper.tex:2376`): for non-countably-generated `I`,
`toRealCantor '' cSet I : Set ℝ` has cardinality `continuum` and distinguishes `I`-quasi-normal
and `I`-$\sigma$-uniform convergence. -/
theorem rem_continuum_real_subspace_quasiNormal_sigmaUniform
    (I : Order.Ideal (Set ℕ)) [I.IsFree] (hncg : ¬ I.IsCountablyGenerated) :
    ∃ X : Set ℝ, #X = Cardinal.continuum.{0} ∧
      ¬ InConvClass X (TendstoIdealQuasiNormal I) (TendstoIdealSigmaUniform I) := by
  refine ⟨toRealCantor '' cSet I, ?_, ?_⟩
  · rw [Cardinal.mk_image_eq isEmbedding_toRealCantor.injective, mk_cSet_eq_continuum hncg]
  · exact (inConvClass_image_iff_of_isEmbedding isEmbedding_toRealCantor (cSet I) I I).2.1.not.mpr
      (cSet_not_inConvClass_quasiNormal_sigmaUniform I hncg)

/-- **Remark 8.4(3)** (`paper.tex:2376`): `toRealBaire '' dSet I : Set ℝ` has cardinality
`continuum` and distinguishes `I`-pointwise and `I`-quasi-normal convergence. -/
theorem rem_continuum_real_subspace_pointwise_quasiNormal (I : Order.Ideal (Set ℕ)) [I.IsFree] :
    ∃ X : Set ℝ, #X = Cardinal.continuum.{0} ∧
      ¬ InConvClass X (TendstoIdealPointwise I) (TendstoIdealQuasiNormal I) := by
  refine ⟨toRealBaire '' dSet I, ?_, ?_⟩
  · rw [Cardinal.mk_image_eq isEmbedding_toRealBaire.injective, mk_dSet_eq_continuum I]
  · exact (inConvClass_image_iff_of_isEmbedding isEmbedding_toRealBaire (dSet I) I I).2.2.not.mpr
      (dSet_not_inConvClass_pointwise_quasiNormal I)

/-- **Remark 8.4** (`paper.tex:2374-2375`): under $\mathfrak{b} < \mathfrak{c}$, the witness
`X : Set ℝ` from Remark 8.3(1) has cardinality strictly less than $\mathfrak{c}$. -/
theorem rem_real_subspace_pointwise_sigmaUniform_lt_continuum
    (I : Order.Ideal (Set ℕ)) [I.IsFree] (hb : Cardinal.boundingNumber < Cardinal.continuum.{0}) :
    ∃ X : Set ℝ,
      (#X : WithTop Cardinal.{0}) =
        nonConv (TendstoIdealPointwise I) (TendstoIdealSigmaUniform I) ∧
      #X < Cardinal.continuum.{0} ∧
      ¬ InConvClass X (TendstoIdealPointwise I) (TendstoIdealSigmaUniform I) := by
  obtain ⟨X, hXcard, hXnot⟩ := rem_real_subspace_pointwise_sigmaUniform I
  refine ⟨X, hXcard, ?_, hXnot⟩
  refine WithTop.coe_lt_coe.mp ?_
  rw [hXcard, cor_nonConv_pointwise_sigmaUniform_eq_bSigmaOne I]
  exact lt_of_le_of_lt (cor_bounds_for_bSigmaOne I).2.2 (WithTop.coe_lt_coe.mpr hb)

end Remark84

/-! ### 4. Real-Subspace Separation Helpers (`paper.tex:2387-2389`) -/

section SeparationHelpers

/-- Any normal Hausdorff space `X : Type` of cardinality `< bSigmaOne I` belongs to
`(I-p, I-σ-u)`. -/
theorem inConvClass_pointwise_sigmaUniform_of_card_lt {X : Type} [TopologicalSpace X] [T4Space X]
    {I : Order.Ideal (Set ℕ)} (hcard : (#X : WithTop Cardinal.{0}) < bSigmaOne I) [I.IsFree] :
    InConvClass X (TendstoIdealPointwise I) (TendstoIdealSigmaUniform I) :=
  inConvClass_iff.mpr ⟨inferInstance, fun _ _ ↦ ⟨thm_pointwise_implies_sigmaUniform_of_card_lt'
    (by simpa [bSigmaOne_def] using hcard),
    fun hf ↦ hf.tendstoIdealQuasiNormal.tendstoIdealPointwise⟩⟩

/-- Any normal Hausdorff space `X : Type` of cardinality `< bSubSOne I` belongs to
`(I-p, I-qn)`. -/
theorem inConvClass_pointwise_quasiNormal_of_card_lt {X : Type} [TopologicalSpace X] [T4Space X]
    {I : Order.Ideal (Set ℕ)} (hcard : (#X : WithTop Cardinal.{0}) < bSubSOne I) :
    InConvClass X (TendstoIdealPointwise I) (TendstoIdealQuasiNormal I) :=
  inConvClass_iff.mpr ⟨inferInstance, fun _ _ ↦ ⟨thm_pointwise_implies_quasiNormal_of_card_lt'
    (by simpa [bSubSOne_def] using hcard),
    fun hf ↦ hf.tendstoIdealPointwise⟩⟩

/-- Any normal Hausdorff space `X : Type` of cardinality `< addOmegaOne I` belongs to
`(I-qn, I-σ-u)`. -/
theorem inConvClass_quasiNormal_sigmaUniform_of_card_lt {X : Type} [TopologicalSpace X] [T4Space X]
    {I : Order.Ideal (Set ℕ)} (hcard : (#X : WithTop Cardinal.{0}) < addOmegaOne I) [I.IsFree] :
    InConvClass X (TendstoIdealQuasiNormal I) (TendstoIdealSigmaUniform I) :=
  inConvClass_iff.mpr ⟨inferInstance, fun _ _ ↦ ⟨thm_quasiNormal_implies_sigmaUniform_of_card_lt'
    (by simpa [addOmegaOne_def] using hcard),
    fun hf ↦ hf.tendstoIdealQuasiNormal⟩⟩

/-- If `bSigmaOne J < bSigmaOne I` for free ideals `I, J`, then there is `X : Set ℝ`
belonging to `(I-p, I-σ-u)` and not to `(J-p, J-σ-u)` (`paper.tex:2387-2389`). -/
theorem exists_real_subspace_separating_pointwise_sigmaUniform
    {I J : Order.Ideal (Set ℕ)} (h : bSigmaOne J < bSigmaOne I) [I.IsFree] [J.IsFree] :
    ∃ X : Set ℝ,
      InConvClass X (TendstoIdealPointwise I) (TendstoIdealSigmaUniform I) ∧
      ¬ InConvClass X (TendstoIdealPointwise J) (TendstoIdealSigmaUniform J) := by
  obtain ⟨X, hXcard, hXnot⟩ := rem_real_subspace_pointwise_sigmaUniform J
  rw [cor_nonConv_pointwise_sigmaUniform_eq_bSigmaOne J] at hXcard
  exact ⟨X, inConvClass_pointwise_sigmaUniform_of_card_lt (hXcard.symm ▸ h), hXnot⟩

/-- If `bSubSOne J < bSubSOne I` with `J` free, then there is `X : Set ℝ` belonging to
`(I-p, I-qn)` and not to `(J-p, J-qn)` (`paper.tex:2388-2389`). -/
theorem exists_real_subspace_separating_pointwise_quasiNormal
    {I J : Order.Ideal (Set ℕ)} (h : bSubSOne J < bSubSOne I) [J.IsFree] :
    ∃ X : Set ℝ,
      InConvClass X (TendstoIdealPointwise I) (TendstoIdealQuasiNormal I) ∧
      ¬ InConvClass X (TendstoIdealPointwise J) (TendstoIdealQuasiNormal J) := by
  obtain ⟨X, hXcard, hXnot⟩ := rem_real_subspace_pointwise_quasiNormal J
  rw [cor_nonConv_pointwise_quasiNormal_eq_bSubSOne J] at hXcard
  exact ⟨X, inConvClass_pointwise_quasiNormal_of_card_lt (hXcard.symm ▸ h), hXnot⟩

/-- If `addOmegaOne J < addOmegaOne I` for free ideals `I, J`, then there is `X : Set ℝ`
belonging to `(I-qn, I-σ-u)` and not to `(J-qn, J-σ-u)` (`paper.tex:2388-2389`). -/
theorem exists_real_subspace_separating_quasiNormal_sigmaUniform
    {I J : Order.Ideal (Set ℕ)} (h : addOmegaOne J < addOmegaOne I) [I.IsFree] [J.IsFree] :
    ∃ X : Set ℝ,
      InConvClass X (TendstoIdealQuasiNormal I) (TendstoIdealSigmaUniform I) ∧
      ¬ InConvClass X (TendstoIdealQuasiNormal J) (TendstoIdealSigmaUniform J) := by
  have hncg : ¬ J.IsCountablyGenerated :=
    (addOmegaOne_lt_top_iff_not_isCountablyGenerated J).mp (lt_of_lt_of_le h le_top)
  obtain ⟨X, hXcard, hXnot⟩ := rem_real_subspace_quasiNormal_sigmaUniform J hncg
  rw [cor_nonConv_quasiNormal_sigmaUniform_eq_addOmegaOne J] at hXcard
  exact ⟨X, inConvClass_quasiNormal_sigmaUniform_of_card_lt (hXcard.symm ▸ h), hXnot⟩

end SeparationHelpers

end Papers.arxiv_2308_09557
