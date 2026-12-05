module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ivo Duentsch, Rafal Gruszczynski, Paula
   Menchon, "Betweenness algebras", arXiv:2309.00159 (v1), https://arxiv.org/abs/2309.00159.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_00159.Defs

/-!
# Canonical Frames and Stone Representation of Betweenness Algebras

This module formalizes Section 7 of Ivo Düntsch, Rafał Gruszczyński, and
Paula Menchón, *Betweenness algebras* (`arXiv:2309.00159v1`), establishing the canonical-frame
simulation properties of (weak, strong) betweenness algebras, closure of the classes of (weak,
strong) betweenness algebras under canonical extensions, the Stone representation embedding into
$\mathfrak{Em}^{ps}(\mathfrak{A})$, and the canonical-frame reduct representation for mixed
betweenness algebras under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2309_00159.lem_S2Q2`,
  `Papers.arxiv_2309_00159.canonS_le_canonQ_fullComplexPS`,
  `Papers.arxiv_2309_00159.IsBetweennessRel.canonS_le_canonQ_fullComplexPS`: ultrafilter
  inclusion characterization `wMIA 𝔄 ↔ canonS 𝔄 ≤ canonQ 𝔄` and its specialization to full
  complex PS-algebras.
- `Papers.arxiv_2309_00159.ABT0.canonQ_bt0`, `Papers.arxiv_2309_00159.ABT1f.canonQ_bt1`,
  `Papers.arxiv_2309_00159.ABT1g.canonS_bt1`, `Papers.arxiv_2309_00159.ABT2.canonQ_bt2`,
  `Papers.arxiv_2309_00159.ABT3.canon_bt3`, `Papers.arxiv_2309_00159.ABT2s.canonQ_bt2s`,
  `Papers.arxiv_2309_00159.ABTW.canonS_btw`, `Papers.arxiv_2309_00159.lem_cmp`,
  `Papers.arxiv_2309_00159.lem_cmp_strong`, `Papers.arxiv_2309_00159.lem_cmp_weak`:
  canonical-frame betweenness properties of `(canonQ 𝔄, canonS 𝔄)`.
- `Papers.arxiv_2309_00159.IsBetweennessAlgebra.canonicalExtPS`,
  `Papers.arxiv_2309_00159.IsWeakBetweennessAlgebra.canonicalExtPS`,
  `Papers.arxiv_2309_00159.IsStrongBetweennessAlgebra.canonicalExtPS`,
  `Papers.arxiv_2309_00159.thm_repalg`, `Papers.arxiv_2309_00159.thm_repalg_weak`,
  `Papers.arxiv_2309_00159.thm_repalg_strong`: closure under canonical extensions and the Stone
  PS-embedding theorem for (weak, strong) betweenness algebras.
- `Papers.arxiv_2309_00159.IsBetweennessAlgebra.isBetweennessRel_canonQ_of_isBinaryMIA`,
  `Papers.arxiv_2309_00159.canonicalExtPS_eq_fullComplexPS_of_isBinaryMIA`,
  `Papers.arxiv_2309_00159.IsBetweennessAlgebra.isRepresentable_of_isBinaryMIA`: canonical
  frame reduct and representability of binary mixed betweenness algebras.

## Source correspondence

- `part_1.tex` (`arXiv:2309.00159v1`), Section 7
  (`\label{sec:repAbtw}`, lines 1078–1226):
  - Lemma 7.1 (`\label{lem:S2Q2}`, lines 1094–1104): `lem_S2Q2`, `canonS_le_canonQ_fullComplexPS`,
    `IsBetweennessRel.canonS_le_canonQ_fullComplexPS`.
  - Lemma 7.2 (`\label{lem:cmp}`, `\label{BT0CF}`–`\label{BTWCF}`, lines 1108–1169):
    `ABT0.canonQ_bt0`, `ABT1f.canonQ_bt1`, `ABT1g.canonS_bt1`, `ABT2.canonQ_bt2`,
    `ABT3.canon_bt3`, `ABT2s.canonQ_bt2s`, `ABTW.canonS_btw`, `lem_cmp`, `lem_cmp_strong`,
    `lem_cmp_weak`.
  - Theorem 7.3 (`\label{thm:repalg}`, lines 1173–1220): `IsBetweennessAlgebra.canonicalExtPS`,
    `IsWeakBetweennessAlgebra.canonicalExtPS`, `IsStrongBetweennessAlgebra.canonicalExtPS`,
    `thm_repalg`, `thm_repalg_weak`, `thm_repalg_strong`.
  - MIA canonical-frame reduct (lines 1223–1224, Footnote 3):
    `IsBetweennessAlgebra.isBetweennessRel_canonQ_of_isBinaryMIA`,
    `IsWeakBetweennessAlgebra.isWeakBetweennessRel_canonQ_of_isBinaryMIA`,
    `IsStrongBetweennessAlgebra.isStrongBetweennessRel_canonQ_of_isBinaryMIA`,
    `canonicalExtPS_eq_fullComplexPS_of_isBinaryMIA`,
    `IsBetweennessAlgebra.isRepresentable_of_isBinaryMIA`.
-/

public section

namespace Papers.arxiv_2309_00159

universe u

/-! ### Internal Boolean and ultrafilter helpers -/

private lemma le_of_inf_compl_eq_bot {A : Type*} [BooleanAlgebra A] {x y : A} (h : x ⊓ yᶜ = ⊥) :
    x ≤ y := by
  calc
    x = x ⊓ (y ⊔ yᶜ) := by simp
    _ = (x ⊓ y) ⊔ (x ⊓ yᶜ) := inf_sup_left x y yᶜ
    _ = x ⊓ y := by rw [h, sup_bot_eq]
    _ ≤ y := inf_le_right

private lemma eq_of_subset_stoneSpectrum {A : Type*} [BooleanAlgebra A] {U₁ U₂ : StoneSpectrum A}
    (h : ∀ x : A, x ∈ U₁ → x ∈ U₂) : U₁ = U₂ := by
  refine SetLike.ext fun x ↦ ⟨h x, fun hx₂ ↦ ?_⟩
  by_contra hx₁
  have hxc₂ : xᶜ ∈ U₂ := h xᶜ (StoneSpectrum.compl_mem_iff.mpr hx₁)
  exact (StoneSpectrum.compl_mem_iff.mp hxc₂) hx₂

private lemma exists_mem_and_compl_mem_of_ne {A : Type*} [BooleanAlgebra A]
    {U₂ U₃ : StoneSpectrum A} (hne : U₂ ≠ U₃) : ∃ x : A, x ∈ U₂ ∧ xᶜ ∈ U₃ := by
  by_contra hall
  push Not at hall
  refine hne (eq_of_subset_stoneSpectrum fun x hx₂ ↦ ?_)
  by_contra hx₃
  exact hall x hx₂ (StoneSpectrum.compl_mem_iff.mpr hx₃)

private lemma nontrivial_set_stoneSpectrum {A : Type*} [BooleanAlgebra A] [Nontrivial A] :
    Nontrivial (Set (StoneSpectrum A)) := by
  obtain ⟨U₀⟩ := (StoneSpectrum.nonempty_iff_nontrivial (B := A)).mpr inferInstance
  exact ⟨⟨∅, {U₀}, (Set.singleton_ne_empty U₀).symm⟩⟩

/-! ### Internal lifting lemmas for two-relation complex PS-algebras -/

private lemma abt0_twoRelComplexPS {W : Type*} {Q S : W → W → W → Prop} (h0 : BT0 Q) :
    ABT0 (twoRelComplexPS Q S) := by
  rw [abt0_iff]; intro X u hu; rw [twoRelComplexPS_poss, mem_possBetw_iff]
  exact ⟨u, hu, u, hu, bt0_iff.mp h0 u⟩

private lemma abt1f_twoRelComplexPS {W : Type*} {Q S : W → W → W → Prop} (h1 : BT1 Q) :
    ABT1f (twoRelComplexPS Q S) := by
  rw [abt1f_iff]; intro X Y u hu; rw [twoRelComplexPS_poss, mem_possBetw_iff] at hu ⊢
  obtain ⟨u₁, hu₁, u₂, hu₂, hQ⟩ := hu
  exact ⟨u₂, hu₂, u₁, hu₁, bt1_iff.mp h1 u₁ u u₂ hQ⟩

private lemma abt1g_twoRelComplexPS {W : Type*} {Q S : W → W → W → Prop} (h1 : BT1 S) :
    ABT1g (twoRelComplexPS Q S) := by
  rw [abt1g_iff]; intro X Y u hu; rw [twoRelComplexPS_suff, mem_suffBetw_iff] at hu ⊢
  exact fun u₁ hu₁ u₂ hu₂ ↦ bt1_iff.mp h1 u₂ u u₁ (hu u₂ hu₂ u₁ hu₁)

private lemma abt2_twoRelComplexPS {W : Type*} {Q S : W → W → W → Prop} (h2 : BT2 Q) :
    ABT2 (twoRelComplexPS Q S) := by
  rw [abt2_iff]; intro X Y Z u ⟨huY, huQ⟩; rw [twoRelComplexPS_poss, mem_possBetw_iff] at huQ ⊢
  obtain ⟨u₁, hu₁X, u₂, hu₂Z, hQ⟩ := huQ
  exact ⟨u₁, ⟨hu₁X, mem_possBetw_iff.mpr ⟨u₁, hu₁X, u, huY, bt2_iff.mp h2 u₁ u u₂ hQ⟩⟩,
    u₂, hu₂Z, hQ⟩

private lemma abt3_twoRelComplexPS {W : Type*} {Q S : W → W → W → Prop}
    (h3 : ∀ u₁ u₂ u₃ : W, Q u₁ u₂ u₃ → S u₁ u₃ u₂ → u₂ = u₃) :
    ABT3 (twoRelComplexPS Q S) := by
  rw [abt3_iff]; intro X Y u hu
  rw [twoRelComplexPS_poss, twoRelComplexPS_suff, mem_possBetw_iff] at hu
  obtain ⟨u₁, hu₁X, u₂, ⟨hu₂S, hu₂Y⟩, hQ⟩ := hu
  by_contra huY
  exact huY (h3 u₁ u u₂ hQ (mem_suffBetw_iff.mp hu₂S u₁ hu₁X u huY) ▸ hu₂Y)

private lemma wMIA_twoRelComplexPS {W : Type*} {Q S : W → W → W → Prop}
    (hle : ∀ u₁ u₂ u₃ : W, S u₁ u₂ u₃ → Q u₁ u₂ u₃) :
    wMIA (twoRelComplexPS Q S) := by
  rw [wMIA_iff]; intro X Y hX hY u₂ hu₂
  obtain ⟨u₁, hu₁⟩ := Set.nonempty_iff_ne_empty.mpr hX
  obtain ⟨u₃, hu₃⟩ := Set.nonempty_iff_ne_empty.mpr hY
  rw [twoRelComplexPS_suff, mem_suffBetw_iff] at hu₂; rw [twoRelComplexPS_poss, mem_possBetw_iff]
  exact ⟨u₁, hu₁, u₃, hu₃, hle u₁ u₂ u₃ (hu₂ u₁ hu₁ u₃ hu₃)⟩

private lemma abtw_twoRelComplexPS {W : Type*} {Q S : W → W → W → Prop} (hw : BTW S) :
    ABTW (twoRelComplexPS Q S) := by
  rw [abtw_iff]; intro X hX u hu
  obtain ⟨v, hv⟩ := Set.nonempty_iff_ne_empty.mpr hX
  rw [twoRelComplexPS_suff, mem_suffBetw_iff] at hu
  exact btw_iff.mp hw v u (hu v hv v hv) ▸ hv

private lemma abt2s_twoRelComplexPS {W : Type*} {Q S : W → W → W → Prop} (h2s : BT2s Q) :
    ABT2s (twoRelComplexPS Q S) := by
  rw [abt2s_iff]; intro X Y hY u₁ hu₁
  obtain ⟨u, huY⟩ := Set.nonempty_iff_ne_empty.mpr hY
  rw [twoRelComplexPS_poss, mem_possBetw_iff]
  exact ⟨u₁, hu₁, u, huY, bt2s_iff.mp h2s u₁ u⟩

private lemma wMIA_fullComplexPS {U : Type*} (B : U → U → U → Prop) : wMIA (fullComplexPS B) := by
  rw [fullComplexPS_def]; exact wMIA_twoRelComplexPS fun _ _ _ h ↦ h

private lemma isBetweennessAlgebra_fullComplexPS {U : Type*} {B : U → U → U → Prop}
    (hB : IsBetweennessRel B) : IsBetweennessAlgebra (fullComplexPS B) := by
  obtain ⟨h0, h1, h2, h3⟩ := isBetweennessRel_iff.mp hB
  rw [fullComplexPS_def, isBetweennessAlgebra_iff]
  exact ⟨abt0_twoRelComplexPS h0, abt1f_twoRelComplexPS h1, abt1g_twoRelComplexPS h1,
    abt2_twoRelComplexPS h2, abt3_twoRelComplexPS (bt3_iff.mp h3),
    wMIA_twoRelComplexPS fun _ _ _ h ↦ h⟩

/-! ### Lemma 7.1: Weak MIA and inclusion of canonical relations -/

/-- A binary PS-algebra `𝔄` satisfies the weak mixed algebra condition `wMIA 𝔄` if and only if
its canonical sufficiency relation `canonS 𝔄` is contained in its canonical possibility relation
`canonQ 𝔄`. -/
theorem lem_S2Q2 {A : Type*} [BooleanAlgebra A] (𝔄 : PSAlgebra A) :
    wMIA 𝔄 ↔ ∀ U₁ U₂ U₃ : StoneSpectrum A, canonS 𝔄 U₁ U₂ U₃ → canonQ 𝔄 U₁ U₂ U₃ := by
  rw [wMIA_iff]
  refine ⟨fun hw U₁ U₂ U₃ hS ↦ ?_, fun hle x y hx hy ↦ ?_⟩
  · obtain ⟨x, hx, z, hz, hgxz⟩ := canonS_iff.mp hS
    rw [canonQ_iff]; intro s hs t ht
    have hxs_mem : x ⊓ s ∈ U₁ := U₁.inf_mem_iff.mpr ⟨hx, hs⟩
    have hzt_mem : z ⊓ t ∈ U₃ := U₃.inf_mem_iff.mpr ⟨hz, ht⟩
    have hxs_ne : x ⊓ s ≠ ⊥ := fun h0 ↦ U₁.bot_notMem (h0 ▸ hxs_mem)
    have hzt_ne : z ⊓ t ≠ ⊥ := fun h0 ↦ U₃.bot_notMem (h0 ▸ hzt_mem)
    have hchain : 𝔄.suff x z ≤ 𝔄.poss s t :=
      (𝔄.suff_anti inf_le_left inf_le_left).trans
        ((hw (x ⊓ s) (z ⊓ t) hxs_ne hzt_ne).trans (𝔄.poss_mono inf_le_right inf_le_right))
    exact U₂.mem_of_le hchain hgxz
  · by_contra hnot
    have hne : 𝔄.suff x y ⊓ (𝔄.poss x y)ᶜ ≠ ⊥ :=
      fun hbot ↦ hnot (le_of_inf_compl_eq_bot hbot)
    obtain ⟨U₁, hx₁⟩ := exists_stoneSpectrum_mem_of_ne_bot hx
    obtain ⟨U₃, hy₃⟩ := exists_stoneSpectrum_mem_of_ne_bot hy
    obtain ⟨U₂, hU₂⟩ := exists_stoneSpectrum_mem_of_ne_bot hne
    obtain ⟨hg₂, hfc₂⟩ := U₂.inf_mem_iff.mp hU₂
    have hS : canonS 𝔄 U₁ U₂ U₃ := canonS_iff.mpr ⟨x, hx₁, y, hy₃, hg₂⟩
    have hf₂ : 𝔄.poss x y ∈ U₂ := canonQ_iff.mp (hle U₁ U₂ U₃ hS) x hx₁ y hy₃
    exact (StoneSpectrum.compl_mem_iff.mp hfc₂) hf₂

/-- In any betweenness algebra `𝔄`, `canonS 𝔄` is contained in `canonQ 𝔄`. -/
theorem IsBetweennessAlgebra.canonS_le_canonQ {A : Type*} [BooleanAlgebra A] {𝔄 : PSAlgebra A}
    (h : IsBetweennessAlgebra 𝔄) :
    ∀ U₁ U₂ U₃ : StoneSpectrum A, canonS 𝔄 U₁ U₂ U₃ → canonQ 𝔄 U₁ U₂ U₃ :=
  (lem_S2Q2 𝔄).mp (isBetweennessAlgebra_iff.mp h).2.2.2.2.2

/-- For every ternary relation `B`, the full complex PS-algebra `fullComplexPS B` satisfies
`canonS (fullComplexPS B) ≤ canonQ (fullComplexPS B)`. -/
theorem canonS_le_canonQ_fullComplexPS {U : Type*} (B : U → U → U → Prop) :
    ∀ U₁ U₂ U₃ : StoneSpectrum (Set U),
      canonS (fullComplexPS B) U₁ U₂ U₃ → canonQ (fullComplexPS B) U₁ U₂ U₃ :=
  (lem_S2Q2 (fullComplexPS B)).mp (wMIA_fullComplexPS B)

/-- For every betweenness frame `(U, B)`, the canonical sufficiency relation of `fullComplexPS B`
is contained in its canonical possibility relation. -/
theorem IsBetweennessRel.canonS_le_canonQ_fullComplexPS {U : Type*} {B : U → U → U → Prop}
    (hB : IsBetweennessRel B) :
    ∀ U₁ U₂ U₃ : StoneSpectrum (Set U),
      canonS (fullComplexPS B) U₁ U₂ U₃ → canonQ (fullComplexPS B) U₁ U₂ U₃ :=
  (isBetweennessAlgebra_fullComplexPS hB).canonS_le_canonQ

/-! ### Lemma 7.2: Betweenness simulation properties of the canonical frame -/

/-- If `𝔄` satisfies `ABT0`, then its canonical possibility relation `canonQ 𝔄` satisfies
`BT0`. -/
theorem ABT0.canonQ_bt0 {A : Type*} [BooleanAlgebra A] {𝔄 : PSAlgebra A} (h : ABT0 𝔄) :
    BT0 (canonQ 𝔄) := by
  rw [bt0_iff]; intro U; rw [canonQ_iff]; intro x hx y hy
  exact U.mem_of_le ((abt0_iff_inf_le_poss 𝔄).mp h x y) (U.inf_mem_iff.mpr ⟨hx, hy⟩)

/-- If `𝔄` satisfies `ABT1f`, then its canonical possibility relation `canonQ 𝔄` satisfies
`BT1`. -/
theorem ABT1f.canonQ_bt1 {A : Type*} [BooleanAlgebra A] {𝔄 : PSAlgebra A} (h : ABT1f 𝔄) :
    BT1 (canonQ 𝔄) := by
  rw [bt1_iff]; intro U₁ U₂ U₃ hQ; rw [canonQ_iff] at hQ ⊢; intro z hz x hx
  exact U₂.mem_of_le (abt1f_iff.mp h x z) (hQ x hx z hz)

/-- If `𝔄` satisfies `ABT1g`, then its canonical sufficiency relation `canonS 𝔄` satisfies
`BT1`. -/
theorem ABT1g.canonS_bt1 {A : Type*} [BooleanAlgebra A] {𝔄 : PSAlgebra A} (h : ABT1g 𝔄) :
    BT1 (canonS 𝔄) := by
  rw [bt1_iff]; intro U₁ U₂ U₃ hS; rw [canonS_iff] at hS ⊢
  obtain ⟨x, hx, z, hz, hgxz⟩ := hS
  exact ⟨z, hz, x, hx, U₂.mem_of_le (abt1g_iff.mp h x z) hgxz⟩

/-- If `𝔄` satisfies `ABT2`, then its canonical possibility relation `canonQ 𝔄` satisfies
`BT2`. -/
theorem ABT2.canonQ_bt2 {A : Type*} [BooleanAlgebra A] {𝔄 : PSAlgebra A} (h : ABT2 𝔄) :
    BT2 (canonQ 𝔄) := by
  rw [bt2_iff]; intro U₁ U₂ U₃ hQ; rw [canonQ_iff] at hQ ⊢; intro x hx y hy
  by_contra hfxy
  let u : A := x ⊓ (𝔄.poss x y)ᶜ
  have hu₁ : u ∈ U₁ := U₁.inf_mem_iff.mpr ⟨hx, StoneSpectrum.compl_mem_iff.mpr hfxy⟩
  have hyf₂ : y ⊓ 𝔄.poss u ⊤ ∈ U₂ := U₂.inf_mem_iff.mpr ⟨hy, hQ u hu₁ ⊤ U₃.top_mem⟩
  have hubot : u ⊓ 𝔄.poss u y = ⊥ := le_bot_iff.mp <| by
    calc
      u ⊓ 𝔄.poss u y ≤ (𝔄.poss x y)ᶜ ⊓ 𝔄.poss x y :=
        inf_le_inf inf_le_right (𝔄.poss_mono inf_le_left le_rfl)
      _ = ⊥ := compl_inf_eq_bot
  have hle_bot : y ⊓ 𝔄.poss u ⊤ ≤ ⊥ := by
    calc
      y ⊓ 𝔄.poss u ⊤ ≤ 𝔄.poss (u ⊓ 𝔄.poss u y) ⊤ := abt2_iff.mp h u y ⊤
      _ = 𝔄.poss ⊥ ⊤ := by rw [hubot]
      _ = ⊥ := 𝔄.poss_bot_left ⊤
  exact U₂.bot_notMem (U₂.mem_of_le hle_bot hyf₂)

/-- If `𝔄` satisfies `ABT3`, then `canonQ 𝔄 U₁ U₂ U₃` and `canonS 𝔄 U₁ U₃ U₂` jointly imply
`U₂ = U₃`. -/
theorem ABT3.canon_bt3 {A : Type*} [BooleanAlgebra A] {𝔄 : PSAlgebra A} (h : ABT3 𝔄) :
    ∀ U₁ U₂ U₃ : StoneSpectrum A, canonQ 𝔄 U₁ U₂ U₃ → canonS 𝔄 U₁ U₃ U₂ → U₂ = U₃ := by
  intro U₁ U₂ U₃ hQ hS
  by_contra hne
  obtain ⟨x, hx₂, hxc₃⟩ := exists_mem_and_compl_mem_of_ne hne
  obtain ⟨a, ha₁, b, hb₂, hgab₃⟩ := canonS_iff.mp hS
  have hbx₂ : b ⊓ x ∈ U₂ := U₂.inf_mem_iff.mpr ⟨hb₂, hx₂⟩
  have hgbx₃ : 𝔄.suff a (b ⊓ x) ∈ U₃ := U₃.mem_of_le (𝔄.suff_anti le_rfl inf_le_left) hgab₃
  have hbxc₃ : (b ⊓ x)ᶜ ∈ U₃ := U₃.mem_of_le (compl_anti inf_le_right) hxc₃
  let z : A := 𝔄.suff a (b ⊓ x) ⊓ (b ⊓ x)ᶜ
  have hz₃ : z ∈ U₃ := U₃.inf_mem_iff.mpr ⟨hgbx₃, hbxc₃⟩
  have hfaz₂ : 𝔄.poss a z ∈ U₂ := canonQ_iff.mp hQ a ha₁ z hz₃
  have hab3 : 𝔄.poss a z ≤ (b ⊓ x)ᶜ := by
    have h' := abt3_iff.mp h a (b ⊓ x)ᶜ
    rwa [compl_compl] at h'
  have hbxc₂ : (b ⊓ x)ᶜ ∈ U₂ := U₂.mem_of_le hab3 hfaz₂
  exact (StoneSpectrum.compl_mem_iff.mp hbxc₂) hbx₂

/-- If `𝔄` satisfies `ABT2s`, then its canonical possibility relation `canonQ 𝔄` satisfies
`BT2s`. -/
theorem ABT2s.canonQ_bt2s {A : Type*} [BooleanAlgebra A] {𝔄 : PSAlgebra A} (h : ABT2s 𝔄) :
    BT2s (canonQ 𝔄) := by
  rw [bt2s_iff]; intro U₁ U₂; rw [canonQ_iff]; intro x hx y hy
  exact U₁.mem_of_le (abt2s_iff.mp h x y (fun h0 ↦ U₂.bot_notMem (h0 ▸ hy))) hx

/-- If `𝔄` satisfies `ABTW`, then its canonical sufficiency relation `canonS 𝔄` satisfies
`BTW`. -/
theorem ABTW.canonS_btw {A : Type*} [BooleanAlgebra A] {𝔄 : PSAlgebra A} (h : ABTW 𝔄) :
    BTW (canonS 𝔄) := by
  rw [btw_iff]
  intro U₁ U₂ hS
  obtain ⟨y₁, hy₁, y₂, hy₂, hgy⟩ := canonS_iff.mp hS
  refine eq_of_subset_stoneSpectrum fun x hx₁ ↦ ?_
  let w : A := x ⊓ (y₁ ⊓ y₂)
  have hw₁ : w ∈ U₁ := U₁.inf_mem_iff.mpr ⟨hx₁, U₁.inf_mem_iff.mpr ⟨hy₁, hy₂⟩⟩
  have hw_ne : w ≠ ⊥ := fun h0 ↦ U₁.bot_notMem (h0 ▸ hw₁)
  have hgw₂ : 𝔄.suff w w ∈ U₂ :=
    U₂.mem_of_le (𝔄.suff_anti (inf_le_right.trans inf_le_left) (inf_le_right.trans inf_le_right))
      hgy
  exact U₂.mem_of_le ((abtw_iff.mp h w hw_ne).trans inf_le_left) hgw₂

/-- Canonical-frame properties of a betweenness algebra `𝔄`: `canonQ 𝔄` satisfies `BT0`, `BT1`,
and `BT2`, `canonS 𝔄` satisfies `BT1`, and `(canonQ 𝔄, canonS 𝔄)` satisfies mixed
antisymmetry. -/
theorem lem_cmp {A : Type*} [BooleanAlgebra A] {𝔄 : PSAlgebra A} (h : IsBetweennessAlgebra 𝔄) :
    BT0 (canonQ 𝔄) ∧ BT1 (canonQ 𝔄) ∧ BT1 (canonS 𝔄) ∧ BT2 (canonQ 𝔄) ∧
      ∀ U₁ U₂ U₃ : StoneSpectrum A, canonQ 𝔄 U₁ U₂ U₃ → canonS 𝔄 U₁ U₃ U₂ → U₂ = U₃ := by
  obtain ⟨h0, h1f, h1g, h2, h3, _⟩ := isBetweennessAlgebra_iff.mp h
  exact ⟨h0.canonQ_bt0, h1f.canonQ_bt1, h1g.canonS_bt1, h2.canonQ_bt2, h3.canon_bt3⟩

/-- For a strong betweenness algebra `𝔄`, the canonical possibility relation `canonQ 𝔄` satisfies
`BT2s`. -/
theorem lem_cmp_strong {A : Type*} [BooleanAlgebra A] {𝔄 : PSAlgebra A}
    (h : IsStrongBetweennessAlgebra 𝔄) : BT2s (canonQ 𝔄) :=
  (isStrongBetweennessAlgebra_iff.mp h).2.2.1.canonQ_bt2s

/-- For a weak betweenness algebra `𝔄`, the canonical sufficiency relation `canonS 𝔄` satisfies
`BTW`. -/
theorem lem_cmp_weak {A : Type*} [BooleanAlgebra A] {𝔄 : PSAlgebra A}
    (h : IsWeakBetweennessAlgebra 𝔄) : BTW (canonS 𝔄) :=
  (isWeakBetweennessAlgebra_iff.mp h).2.2.2.2.canonS_btw

/-! ### Theorem 7.3: Canonical extension closure and Stone representation -/

/-- The canonical extension `canonicalExtPS 𝔄` of a betweenness algebra `𝔄` is a betweenness
algebra. -/
theorem IsBetweennessAlgebra.canonicalExtPS {A : Type*} [BooleanAlgebra A] {𝔄 : PSAlgebra A}
    (h : IsBetweennessAlgebra 𝔄) :
    IsBetweennessAlgebra (Papers.arxiv_2309_00159.canonicalExtPS 𝔄) := by
  obtain ⟨h0, h1f, h1g, h2, h3⟩ := lem_cmp h
  rw [canonicalExtPS_def, isBetweennessAlgebra_iff]
  exact ⟨abt0_twoRelComplexPS h0, abt1f_twoRelComplexPS h1f, abt1g_twoRelComplexPS h1g,
    abt2_twoRelComplexPS h2, abt3_twoRelComplexPS h3, wMIA_twoRelComplexPS h.canonS_le_canonQ⟩

/-- The canonical extension `canonicalExtPS 𝔄` of a weak betweenness algebra `𝔄` is a weak
betweenness algebra. -/
theorem IsWeakBetweennessAlgebra.canonicalExtPS {A : Type*} [BooleanAlgebra A] {𝔄 : PSAlgebra A}
    (h : IsWeakBetweennessAlgebra 𝔄) :
    IsWeakBetweennessAlgebra (Papers.arxiv_2309_00159.canonicalExtPS 𝔄) := by
  obtain ⟨h0, h1f, h1g, h2, hw⟩ := isWeakBetweennessAlgebra_iff.mp h
  rw [canonicalExtPS_def, isWeakBetweennessAlgebra_iff]
  exact ⟨abt0_twoRelComplexPS h0.canonQ_bt0, abt1f_twoRelComplexPS h1f.canonQ_bt1,
    abt1g_twoRelComplexPS h1g.canonS_bt1, abt2_twoRelComplexPS h2.canonQ_bt2,
    abtw_twoRelComplexPS hw.canonS_btw⟩

/-- The canonical extension `canonicalExtPS 𝔄` of a strong betweenness algebra `𝔄` is a strong
betweenness algebra. -/
theorem IsStrongBetweennessAlgebra.canonicalExtPS {A : Type*} [BooleanAlgebra A]
    {𝔄 : PSAlgebra A} (h : IsStrongBetweennessAlgebra 𝔄) :
    IsStrongBetweennessAlgebra (Papers.arxiv_2309_00159.canonicalExtPS 𝔄) := by
  have hb : IsBetweennessAlgebra 𝔄 := prop_strong_b_algebra_is_b_algebra h
  obtain ⟨_, h1f, h1g, _, h3⟩ := lem_cmp hb
  rw [canonicalExtPS_def, isStrongBetweennessAlgebra_iff]
  exact ⟨abt1f_twoRelComplexPS h1f, abt1g_twoRelComplexPS h1g,
    abt2s_twoRelComplexPS (lem_cmp_strong h), abt3_twoRelComplexPS h3,
    wMIA_twoRelComplexPS hb.canonS_le_canonQ⟩

/-- The canonical extension `canonicalExtPS 𝔄` of a literal strong betweenness algebra `𝔄` is a
literal strong betweenness algebra. -/
theorem IsLiteralStrongBetweennessAlgebra.canonicalExtPS {A : Type*} [BooleanAlgebra A]
    {𝔄 : PSAlgebra A} (h : IsLiteralStrongBetweennessAlgebra 𝔄) :
    IsLiteralStrongBetweennessAlgebra (Papers.arxiv_2309_00159.canonicalExtPS 𝔄) := by
  obtain ⟨h1f, h2s, h3, hw⟩ := isLiteralStrongBetweennessAlgebra_iff.mp h
  rw [canonicalExtPS_def, isLiteralStrongBetweennessAlgebra_iff]
  exact ⟨abt1f_twoRelComplexPS h1f.canonQ_bt1, abt2s_twoRelComplexPS h2s.canonQ_bt2s,
    abt3_twoRelComplexPS h3.canon_bt3, wMIA_twoRelComplexPS ((lem_S2Q2 𝔄).mp hw)⟩

/-- Stone representation for betweenness algebras: if `𝔄` is a betweenness algebra on a
nontrivial Boolean algebra `A`, then `canonicalExtPS 𝔄` is a betweenness algebra on the
nontrivial Boolean algebra `Set (StoneSpectrum A)` and `stonePSHom 𝔄` is an injective PS-algebra
homomorphism inducing an isomorphism onto its image subalgebra. -/
theorem thm_repalg {A : Type*} [BooleanAlgebra A] [Nontrivial A] {𝔄 : PSAlgebra A}
    (h : IsBetweennessAlgebra 𝔄) :
    IsBetweennessAlgebra (canonicalExtPS 𝔄) ∧
      Nontrivial (Set (StoneSpectrum A)) ∧
      Function.Injective (stonePSHom 𝔄) ∧
      Nonempty (PSEquiv 𝔄 (PSSubalgebra.range (stonePSHom 𝔄)).toPSAlgebra) :=
  ⟨h.canonicalExtPS, nontrivial_set_stoneSpectrum, stonePSHom_injective 𝔄,
    ⟨PSSubalgebra.equivRangeOfInjective (stonePSHom 𝔄) (stonePSHom_injective 𝔄)⟩⟩

/-- Stone representation for weak betweenness algebras: if `𝔄` is a weak betweenness algebra on a
nontrivial Boolean algebra `A`, then `canonicalExtPS 𝔄` is a weak betweenness algebra on the
nontrivial Boolean algebra `Set (StoneSpectrum A)` and `stonePSHom 𝔄` is an injective PS-algebra
homomorphism inducing an isomorphism onto its image subalgebra. -/
theorem thm_repalg_weak {A : Type*} [BooleanAlgebra A] [Nontrivial A] {𝔄 : PSAlgebra A}
    (h : IsWeakBetweennessAlgebra 𝔄) :
    IsWeakBetweennessAlgebra (canonicalExtPS 𝔄) ∧
      Nontrivial (Set (StoneSpectrum A)) ∧
      Function.Injective (stonePSHom 𝔄) ∧
      Nonempty (PSEquiv 𝔄 (PSSubalgebra.range (stonePSHom 𝔄)).toPSAlgebra) :=
  ⟨h.canonicalExtPS, nontrivial_set_stoneSpectrum, stonePSHom_injective 𝔄,
    ⟨PSSubalgebra.equivRangeOfInjective (stonePSHom 𝔄) (stonePSHom_injective 𝔄)⟩⟩

/-- Stone representation for strong betweenness algebras: if `𝔄` is a strong betweenness algebra
on a nontrivial Boolean algebra `A`, then `canonicalExtPS 𝔄` is a strong betweenness algebra on
the nontrivial Boolean algebra `Set (StoneSpectrum A)` and `stonePSHom 𝔄` is an injective
PS-algebra homomorphism inducing an isomorphism onto its image subalgebra. -/
theorem thm_repalg_strong {A : Type*} [BooleanAlgebra A] [Nontrivial A] {𝔄 : PSAlgebra A}
    (h : IsStrongBetweennessAlgebra 𝔄) :
    IsStrongBetweennessAlgebra (canonicalExtPS 𝔄) ∧
      Nontrivial (Set (StoneSpectrum A)) ∧
      Function.Injective (stonePSHom 𝔄) ∧
      Nonempty (PSEquiv 𝔄 (PSSubalgebra.range (stonePSHom 𝔄)).toPSAlgebra) :=
  ⟨h.canonicalExtPS, nontrivial_set_stoneSpectrum, stonePSHom_injective 𝔄,
    ⟨PSSubalgebra.equivRangeOfInjective (stonePSHom 𝔄) (stonePSHom_injective 𝔄)⟩⟩

/-! ### Canonical-frame reduct and representability of binary mixed betweenness algebras -/

/-- If a betweenness algebra `𝔄` is a binary mixed algebra (`canonQ 𝔄 = canonS 𝔄`), then the
reduct `(StoneSpectrum A, canonQ 𝔄)` of its canonical frame is a betweenness frame. -/
theorem IsBetweennessAlgebra.isBetweennessRel_canonQ_of_isBinaryMIA {A : Type*}
    [BooleanAlgebra A] {𝔄 : PSAlgebra A} (h : IsBetweennessAlgebra 𝔄) (hmia : IsBinaryMIA 𝔄) :
    IsBetweennessRel (canonQ 𝔄) := by
  obtain ⟨h0, h1f, _, h2, h3⟩ := lem_cmp h
  rw [isBetweennessRel_iff]
  refine ⟨h0, h1f, h2, bt3_iff.mpr fun U₁ U₂ U₃ hQ₁ hQ₂ ↦ h3 U₁ U₂ U₃ hQ₁ ?_⟩
  rwa [← isBinaryMIA_iff.mp hmia]

/-- If a weak betweenness algebra `𝔄` is a binary mixed algebra (`canonQ 𝔄 = canonS 𝔄`), then
the reduct `(StoneSpectrum A, canonQ 𝔄)` of its canonical frame is a weak betweenness frame. -/
theorem IsWeakBetweennessAlgebra.isWeakBetweennessRel_canonQ_of_isBinaryMIA {A : Type*}
    [BooleanAlgebra A] {𝔄 : PSAlgebra A} (h : IsWeakBetweennessAlgebra 𝔄)
    (hmia : IsBinaryMIA 𝔄) :
    IsWeakBetweennessRel (canonQ 𝔄) := by
  obtain ⟨h0, h1f, _, h2, hw⟩ := isWeakBetweennessAlgebra_iff.mp h
  rw [isWeakBetweennessRel_iff]
  refine ⟨h0.canonQ_bt0, h1f.canonQ_bt1, h2.canonQ_bt2, ?_⟩
  rw [isBinaryMIA_iff.mp hmia]
  exact hw.canonS_btw

/-- If a strong betweenness algebra `𝔄` is a binary mixed algebra (`canonQ 𝔄 = canonS 𝔄`), then
the reduct `(StoneSpectrum A, canonQ 𝔄)` of its canonical frame is a strong betweenness frame. -/
theorem IsStrongBetweennessAlgebra.isStrongBetweennessRel_canonQ_of_isBinaryMIA {A : Type*}
    [BooleanAlgebra A] {𝔄 : PSAlgebra A} (h : IsStrongBetweennessAlgebra 𝔄)
    (hmia : IsBinaryMIA 𝔄) :
    IsStrongBetweennessRel (canonQ 𝔄) := by
  have hb := (prop_strong_b_algebra_is_b_algebra h).isBetweennessRel_canonQ_of_isBinaryMIA hmia
  obtain ⟨h0, h1, _, h3⟩ := isBetweennessRel_iff.mp hb
  rw [isStrongBetweennessRel_iff]
  exact ⟨h0, h1, lem_cmp_strong h, h3⟩

/-- For any binary mixed algebra `𝔄`, the canonical extension `canonicalExtPS 𝔄` coincides with
the full complex PS-algebra `fullComplexPS (canonQ 𝔄)` of its canonical possibility relation. -/
theorem canonicalExtPS_eq_fullComplexPS_of_isBinaryMIA {A : Type*} [BooleanAlgebra A]
    {𝔄 : PSAlgebra A} (hmia : IsBinaryMIA 𝔄) :
    canonicalExtPS 𝔄 = fullComplexPS (canonQ 𝔄) := by
  rw [canonicalExtPS_def, fullComplexPS_def, ← isBinaryMIA_iff.mp hmia]

/-- Every binary mixed betweenness algebra on a nontrivial Boolean algebra is representable over
the nonempty betweenness frame `(StoneSpectrum A, canonQ 𝔄)` via the Stone PS-embedding. -/
theorem IsBetweennessAlgebra.isRepresentable_of_isBinaryMIA {A : Type u} [BooleanAlgebra A]
    [Nontrivial A] {𝔄 : PSAlgebra A} (h : IsBetweennessAlgebra 𝔄) (hmia : IsBinaryMIA 𝔄) :
    IsRepresentableBetweennessAlgebra 𝔄 := by
  rw [isRepresentableBetweennessAlgebra_iff_exists_injective]
  refine ⟨h, StoneSpectrum A, (StoneSpectrum.nonempty_iff_nontrivial (B := A)).mpr inferInstance,
    canonQ 𝔄, h.isBetweennessRel_canonQ_of_isBinaryMIA hmia, ?_⟩
  rw [← canonicalExtPS_eq_fullComplexPS_of_isBinaryMIA hmia]
  exact ⟨stonePSHom 𝔄, stonePSHom_injective 𝔄⟩

/-- Every weak betweenness algebra that is a binary mixed algebra on a nontrivial Boolean algebra
embeds via `stonePSHom 𝔄` into the full complex PS-algebra of the nonempty weak betweenness frame
`(StoneSpectrum A, canonQ 𝔄)`. -/
theorem IsWeakBetweennessAlgebra.exists_injective_fullComplexPS_of_isBinaryMIA {A : Type u}
    [BooleanAlgebra A] [Nontrivial A] {𝔄 : PSAlgebra A} (h : IsWeakBetweennessAlgebra 𝔄)
    (hmia : IsBinaryMIA 𝔄) :
    Nonempty (StoneSpectrum A) ∧
      IsWeakBetweennessRel (canonQ 𝔄) ∧
      ∃ φ : PSHom 𝔄 (fullComplexPS (canonQ 𝔄)), Function.Injective φ := by
  refine ⟨(StoneSpectrum.nonempty_iff_nontrivial (B := A)).mpr inferInstance,
    h.isWeakBetweennessRel_canonQ_of_isBinaryMIA hmia, ?_⟩
  rw [← canonicalExtPS_eq_fullComplexPS_of_isBinaryMIA hmia]
  exact ⟨stonePSHom 𝔄, stonePSHom_injective 𝔄⟩

/-- Every strong betweenness algebra that is a binary mixed algebra on a nontrivial Boolean
algebra embeds via `stonePSHom 𝔄` into the full complex PS-algebra of the nonempty strong
betweenness frame `(StoneSpectrum A, canonQ 𝔄)`. -/
theorem IsStrongBetweennessAlgebra.exists_injective_fullComplexPS_of_isBinaryMIA {A : Type u}
    [BooleanAlgebra A] [Nontrivial A] {𝔄 : PSAlgebra A} (h : IsStrongBetweennessAlgebra 𝔄)
    (hmia : IsBinaryMIA 𝔄) :
    Nonempty (StoneSpectrum A) ∧
      IsStrongBetweennessRel (canonQ 𝔄) ∧
      ∃ φ : PSHom 𝔄 (fullComplexPS (canonQ 𝔄)), Function.Injective φ := by
  refine ⟨(StoneSpectrum.nonempty_iff_nontrivial (B := A)).mpr inferInstance,
    h.isStrongBetweennessRel_canonQ_of_isBinaryMIA hmia, ?_⟩
  rw [← canonicalExtPS_eq_fullComplexPS_of_isBinaryMIA hmia]
  exact ⟨stonePSHom 𝔄, stonePSHom_injective 𝔄⟩

end Papers.arxiv_2309_00159
