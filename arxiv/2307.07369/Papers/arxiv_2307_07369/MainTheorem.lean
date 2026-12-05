module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Todd Eisworth, "Galvin’s conjecture and
   weakly precipitous ideals", arXiv:2307.07369, https://arxiv.org/abs/2307.07369, DOI:
   https://doi.org/10.1090/proc/17299. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.SetTheory.Cardinal.RamseyCardinal
public import PaperLib.SetTheory.Forcing.GenericUltrafilter
public import Papers.arxiv_2307_07369.RaghavanTodorcevic
public import Papers.arxiv_2307_07369.SaturatedPairs

import Papers.arxiv_2307_07369.GenericSaturation
import Papers.arxiv_2307_07369.RamseyWeaklyPrecipitous

/-!
# Main Theorem: Galvin's Conjecture from Ramsey Cardinals or Nice Generic Ultrafilters

This module formalizes the Main Theorem (Sections 1 and 5) of
Todd Eisworth, *Galvin's Conjecture and Weakly Precipitous Ideals* (`arXiv:2307.07369`):
if there exists a Ramsey cardinal (or more generally, a generic elementary embedding with
critical point `ω₁` well-founded out to the image of `(2 ^ (2 ^ ℵ₁))⁺`), then for every
uncountable set of reals `X : Set ℝ` and every finite coloring `c : [X]^2 → Fin l`, there is a
subset `Y ⊆ X` homeomorphic to `ℚ` on which `c` assumes at most two colors.

## Main declarations

- `Papers.arxiv_2307_07369.galvin_of_isNiceTo_aleph_one`
- `Papers.arxiv_2307_07369.galvin_of_isNiceTo`
- `Papers.arxiv_2307_07369.galvin_finset_of_isNiceTo`
- `Papers.arxiv_2307_07369.galvin_of_exists_isRamsey_aleph_one`
- `Papers.arxiv_2307_07369.galvin_of_exists_isRamsey`
- `Papers.arxiv_2307_07369.galvin_finset_of_exists_isRamsey`

## Source correspondence

- `main.tex` Sections 1 & 5 (Main Theorem):
  - `galvin_of_isNiceTo_aleph_one`, `galvin_of_isNiceTo`, `galvin_finset_of_isNiceTo`,
    `galvin_of_exists_isRamsey_aleph_one`, `galvin_of_exists_isRamsey`,
    `galvin_finset_of_exists_isRamsey`
-/

@[expose] public section

open Cardinal Forcing Order Set

namespace Papers.arxiv_2307_07369

section RestrictColoring

private def restrictSym2OffDiag {X X' : Set ℝ} (hsub : X' ⊆ X)
    (p : {p : Sym2 X' // ¬ p.IsDiag}) : {p : Sym2 X // ¬ p.IsDiag} :=
  ⟨p.1.map fun x ↦ ⟨x.1, hsub x.2⟩, by
    rcases p with ⟨q, hq⟩
    induction q using Sym2.ind with
    | _ a b =>
      change ¬ (s((⟨a.1, hsub a.2⟩ : X), (⟨b.1, hsub b.2⟩ : X))).IsDiag
      rw [Sym2.mk_isDiag_iff] at hq ⊢
      exact fun heq ↦ hq (Subtype.ext (congrArg (Subtype.val : X → ℝ) heq))⟩

private lemma exists_subset_mk_eq_aleph_one_of_not_countable {X : Set ℝ} (hX : ¬ X.Countable) :
    ∃ X' : Set ℝ, X' ⊆ X ∧ #X' = ℵ₁ := by
  have hlt0 : (ℵ₀ : Cardinal.{0}) < #X :=
    lt_of_not_ge fun hle ↦ hX (Cardinal.le_aleph0_iff_set_countable.mp hle)
  exact Cardinal.le_mk_iff_exists_subset.mp (Cardinal.aleph_one_le_iff.mpr hlt0)

end RestrictColoring

section MainTheoremFromNice

/-- **Main Theorem (generic-embedding form for `#X = ℵ₁`)**: if there is a
generic ultrafilter `t : GenericUltrafilter P (ℵ₁ : Cardinal.{0}).ord.ToType` (`[Nonempty P]`)
nice to `(2 ^ (2 ^ ℵ₁))⁺`, then for every `X : Set ℝ` of cardinality `ℵ₁` and every finite
coloring `c : {p : Sym2 X // ¬ p.IsDiag} → Fin l`, there exist a subset `Y ⊆ X` homeomorphic to `ℚ`
and colors `i, j : Fin l` such that `c` takes only values in `{i, j}` on pairs from `Y`. -/
theorem galvin_of_isNiceTo_aleph_one.{w'}
    {P : Type w'} [Preorder P] [Nonempty P]
    {t : GenericUltrafilter P (ℵ₁ : Cardinal.{0}).ord.ToType}
    (ht :
      t.IsNiceTo (Order.succ ((2 : Cardinal.{0}) ^ ((2 : Cardinal.{0}) ^ (ℵ₁ : Cardinal.{0})))))
    {X : Set ℝ} (hX : #X = ℵ₁) {l : ℕ} (c : {p : Sym2 X // ¬ p.IsDiag} → Fin l) :
    ∃ Y : Set ℝ, ∃ hYX : Y ⊆ X, Nonempty (Y ≃ₜ ℚ) ∧ ∃ i j : Fin l,
      ∀ a (ha : a ∈ Y) b (hb : b ∈ Y) (h : a ≠ b),
        c ⟨s(⟨a, hYX ha⟩, ⟨b, hYX hb⟩),
          mt Sym2.mk_isDiag_iff.mp (Subtype.ext_iff.not.mpr h)⟩ = i ∨
        c ⟨s(⟨a, hYX ha⟩, ⟨b, hYX hb⟩),
          mt Sym2.mk_isDiag_iff.mp (Subtype.ext_iff.not.mpr h)⟩ = j := by
  obtain ⟨i, j, hwin⟩ := exists_isWinningColorPair_of_isNiceTo ht hX c
  obtain ⟨Y, hYX, hYrat, hYcol⟩ := setIsWinningColorPair_exists_ratHomeomorph_subset hwin
  exact ⟨Y, hYX, hYrat, i, j, hYcol⟩

/-- **Main Theorem (generic-embedding form for any uncountable `X ⊆ ℝ`)**:
if there is a generic ultrafilter `t : GenericUltrafilter P (ℵ₁ : Cardinal.{0}).ord.ToType`
(`[Nonempty P]`) nice to `(2 ^ (2 ^ ℵ₁))⁺`, then for every uncountable set `X : Set ℝ` and every
finite coloring `c : {p : Sym2 X // ¬ p.IsDiag} → Fin l`, there exist a subset `Y ⊆ X`
homeomorphic to `ℚ` and colors `i, j : Fin l` such that `c` takes only values in `{i, j}` on pairs
from `Y`. -/
theorem galvin_of_isNiceTo.{w'}
    {P : Type w'} [Preorder P] [Nonempty P]
    {t : GenericUltrafilter P (ℵ₁ : Cardinal.{0}).ord.ToType}
    (ht :
      t.IsNiceTo (Order.succ ((2 : Cardinal.{0}) ^ ((2 : Cardinal.{0}) ^ (ℵ₁ : Cardinal.{0})))))
    {X : Set ℝ} (hX : ¬ X.Countable) {l : ℕ} (c : {p : Sym2 X // ¬ p.IsDiag} → Fin l) :
    ∃ Y : Set ℝ, ∃ hYX : Y ⊆ X, Nonempty (Y ≃ₜ ℚ) ∧ ∃ i j : Fin l,
      ∀ a (ha : a ∈ Y) b (hb : b ∈ Y) (h : a ≠ b),
        c ⟨s(⟨a, hYX ha⟩, ⟨b, hYX hb⟩),
          mt Sym2.mk_isDiag_iff.mp (Subtype.ext_iff.not.mpr h)⟩ = i ∨
        c ⟨s(⟨a, hYX ha⟩, ⟨b, hYX hb⟩),
          mt Sym2.mk_isDiag_iff.mp (Subtype.ext_iff.not.mpr h)⟩ = j := by
  obtain ⟨X', hX'X, hX'card⟩ := exists_subset_mk_eq_aleph_one_of_not_countable hX
  obtain ⟨Y, hYX', hYrat, i, j, hYcol⟩ :=
    galvin_of_isNiceTo_aleph_one ht hX'card (c ∘ restrictSym2OffDiag hX'X)
  exact ⟨Y, hYX'.trans hX'X, hYrat, i, j, fun a ha b hb h ↦ hYcol a ha b hb h⟩

/-- **Main Theorem (generic-embedding form on `[X]^2`)**: for every
uncountable `X : Set ℝ` and every coloring `c : {s : Finset X // s.card = 2} → Fin l`, there exist
a subset `Y₀ : Set X` (with ambient image `Y = Subtype.val '' Y₀ ⊆ X` homeomorphic to `ℚ`) and
colors `i, j : Fin l` such that `c s ∈ {i, j}` for every 2-element subset `s ⊆ Y₀`. -/
theorem galvin_finset_of_isNiceTo.{w'}
    {P : Type w'} [Preorder P] [Nonempty P]
    {t : GenericUltrafilter P (ℵ₁ : Cardinal.{0}).ord.ToType}
    (ht :
      t.IsNiceTo (Order.succ ((2 : Cardinal.{0}) ^ ((2 : Cardinal.{0}) ^ (ℵ₁ : Cardinal.{0})))))
    {X : Set ℝ} (hX : ¬ X.Countable) {l : ℕ} (c : {s : Finset X // s.card = 2} → Fin l) :
    ∃ Y₀ : Set X, Nonempty (Y₀ ≃ₜ ℚ) ∧
      Nonempty ((Subtype.val '' Y₀ : Set ℝ) ≃ₜ ℚ) ∧ ∃ i j : Fin l,
        ∀ s : {s : Finset X // s.card = 2}, (s.1 : Set X) ⊆ Y₀ → c s = i ∨ c s = j := by
  obtain ⟨X', hX'X, hX'card⟩ := exists_subset_mk_eq_aleph_one_of_not_countable hX
  let emb : X' ↪ X := ⟨fun x ↦ ⟨x.1, hX'X x.2⟩,
    fun _ _ h ↦ Subtype.ext (congrArg (Subtype.val : X → ℝ) h)⟩
  let c' : {s : Finset X' // s.card = 2} → Fin l := fun s ↦
    c ⟨s.1.map emb, (Finset.card_map emb).trans s.2⟩
  obtain ⟨i, j, hwin⟩ :=
    exists_isWinningColorPair_of_isNiceTo ht hX'card (c' ∘ offDiagEquivFinsetCardTwo X')
  obtain ⟨Z₀, ⟨hZ₀rat⟩, ⟨hZrat⟩, hZcol⟩ :=
    exists_ratHomeomorph_subset_of_isWinningColorPair_finset c' hwin
  let Y₀ : Set X := emb '' Z₀
  let hhomeo : Z₀ ≃ₜ Y₀ :=
    { toFun := fun z ↦ ⟨emb z.1, z.1, z.2, rfl⟩
      invFun := fun y ↦ ⟨⟨y.1.1, by rcases y with ⟨_, ⟨z, _, rfl⟩⟩; exact z.2⟩,
        by rcases y with ⟨_, ⟨z, hz, rfl⟩⟩; exact hz⟩
      left_inv := fun z ↦ by cases z; rfl
      right_inv := fun y ↦ by rcases y with ⟨_, ⟨z, hz, rfl⟩⟩; rfl
      continuous_toFun :=
        ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _).subtype_mk _
      continuous_invFun :=
        ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk
          (fun y ↦ by rcases y with ⟨_, ⟨z, _, rfl⟩⟩; exact z.2)).subtype_mk
          (fun y ↦ by rcases y with ⟨_, ⟨z, hz, rfl⟩⟩; exact hz) }
  have himg_eq : (Subtype.val '' Y₀ : Set ℝ) = Subtype.val '' Z₀ := by
    ext r; simp only [Y₀, emb, mem_image, Subtype.exists]
    exact ⟨fun ⟨x, hxX, ⟨z, hzX', hzZ, hzr⟩, hxr⟩ ↦
        ⟨z, hzX', hzZ, (congrArg (Subtype.val : X → ℝ) hzr).trans hxr⟩,
      fun ⟨z, hzX', hzZ, hzr⟩ ↦ ⟨z, hX'X hzX', ⟨z, hzX', hzZ, rfl⟩, hzr⟩⟩
  refine ⟨Y₀, ⟨hhomeo.symm.trans hZ₀rat⟩, himg_eq ▸ ⟨hZrat⟩, i, j, fun s hs ↦ ?_⟩
  have hsub_emb : ∀ x ∈ s.1, ∃ z : X', emb z = x := fun x hx ↦ by
    obtain ⟨z, _, rfl⟩ := hs hx; exact ⟨z, rfl⟩
  let s' : Finset X' := s.1.attach.map
    ⟨fun x ↦ (hsub_emb x.1 x.2).choose, fun x y h ↦ Subtype.ext (by
      dsimp only at h
      have h1 := (hsub_emb x.1 x.2).choose_spec
      have h2 := (hsub_emb y.1 y.2).choose_spec
      rw [h] at h1; exact (h1.symm.trans h2))⟩
  have hs'_card : s'.card = 2 := by simp [s', s.2]
  have hs'_sub : (s' : Set X') ⊆ Z₀ := by
    rintro z hz; simp only [s', Finset.coe_map, mem_image,
      Finset.mem_coe, Finset.mem_attach, true_and] at hz
    obtain ⟨x, rfl⟩ := hz
    obtain ⟨w, hwZ, hw_eq⟩ := hs x.2
    have hspec := (hsub_emb x.1 x.2).choose_spec
    change (hsub_emb x.1 x.2).choose ∈ Z₀
    exact (emb.injective (hspec.trans hw_eq.symm)) ▸ hwZ
  have hs_map : s'.map emb = s.1 := by
    ext x; simp only [Finset.mem_map]
    refine ⟨?_, fun hx ↦ ⟨(hsub_emb x hx).choose, ?_, (hsub_emb x hx).choose_spec⟩⟩
    · rintro ⟨y, hy, rfl⟩
      simp only [s', Finset.mem_map, Finset.mem_attach, true_and] at hy
      obtain ⟨a, rfl⟩ := hy
      change emb (hsub_emb a.1 a.2).choose ∈ s.1
      rw [(hsub_emb a.1 a.2).choose_spec]; exact a.2
    · simp only [s', Finset.mem_map, Finset.mem_attach, true_and]
      exact ⟨⟨x, hx⟩, rfl⟩
  have hres := hZcol ⟨s', hs'_card⟩ hs'_sub
  have hc_eq : c' ⟨s', hs'_card⟩ = c s := by
    dsimp only [c']; congr 1; exact Subtype.ext hs_map
  rwa [hc_eq] at hres

end MainTheoremFromNice

section MainTheoremFromRamsey

/-- **Main Theorem (Ramsey-cardinal form for `#X = ℵ₁`)**: if there exists
a Ramsey cardinal `lam : Cardinal.{0}`, then for every `X : Set ℝ` of cardinality `ℵ₁` and every
finite coloring `c : {p : Sym2 X // ¬ p.IsDiag} → Fin l`, there exist a subset `Y ⊆ X`
homeomorphic to `ℚ` and colors `i, j : Fin l` such that `c` takes only values in `{i, j}` on pairs
from `Y`. -/
theorem galvin_of_exists_isRamsey_aleph_one
    (hram : ∃ lam : Cardinal.{0}, lam.IsRamsey)
    {X : Set ℝ} (hX : #X = ℵ₁) {l : ℕ} (c : {p : Sym2 X // ¬ p.IsDiag} → Fin l) :
    ∃ Y : Set ℝ, ∃ hYX : Y ⊆ X, Nonempty (Y ≃ₜ ℚ) ∧ ∃ i j : Fin l,
      ∀ a (ha : a ∈ Y) b (hb : b ∈ Y) (h : a ≠ b),
        c ⟨s(⟨a, hYX ha⟩, ⟨b, hYX hb⟩),
          mt Sym2.mk_isDiag_iff.mp (Subtype.ext_iff.not.mpr h)⟩ = i ∨
        c ⟨s(⟨a, hYX ha⟩, ⟨b, hYX hb⟩),
          mt Sym2.mk_isDiag_iff.mp (Subtype.ext_iff.not.mpr h)⟩ = j := by
  obtain ⟨P, _, _, t, ht⟩ := exists_isNiceTo_of_exists_isRamsey hram
  exact galvin_of_isNiceTo_aleph_one ht hX c

/-- **Main Theorem (Ramsey-cardinal form for any uncountable `X ⊆ ℝ`)**:
if there exists a Ramsey cardinal `lam : Cardinal.{0}`, then for every uncountable set `X : Set ℝ`
and every finite coloring `c : {p : Sym2 X // ¬ p.IsDiag} → Fin l`, there exist a subset `Y ⊆ X`
homeomorphic to `ℚ` and colors `i, j : Fin l` such that `c` takes only values in `{i, j}` on pairs
from `Y`. -/
theorem galvin_of_exists_isRamsey
    (hram : ∃ lam : Cardinal.{0}, lam.IsRamsey)
    {X : Set ℝ} (hX : ¬ X.Countable) {l : ℕ} (c : {p : Sym2 X // ¬ p.IsDiag} → Fin l) :
    ∃ Y : Set ℝ, ∃ hYX : Y ⊆ X, Nonempty (Y ≃ₜ ℚ) ∧ ∃ i j : Fin l,
      ∀ a (ha : a ∈ Y) b (hb : b ∈ Y) (h : a ≠ b),
        c ⟨s(⟨a, hYX ha⟩, ⟨b, hYX hb⟩),
          mt Sym2.mk_isDiag_iff.mp (Subtype.ext_iff.not.mpr h)⟩ = i ∨
        c ⟨s(⟨a, hYX ha⟩, ⟨b, hYX hb⟩),
          mt Sym2.mk_isDiag_iff.mp (Subtype.ext_iff.not.mpr h)⟩ = j := by
  obtain ⟨P, _, _, t, ht⟩ := exists_isNiceTo_of_exists_isRamsey hram
  exact galvin_of_isNiceTo ht hX c

/-- **Main Theorem (Ramsey-cardinal form on `[X]^2`)**: if there exists
a Ramsey cardinal `lam : Cardinal.{0}`, then for every uncountable set `X : Set ℝ` and every
coloring `c : {s : Finset X // s.card = 2} → Fin l`, there exist a subset `Y₀ : Set X` (with
ambient image `Y = Subtype.val '' Y₀ ⊆ X` homeomorphic to `ℚ`) and colors `i, j : Fin l` such that
`c s ∈ {i, j}` for every 2-element subset `s ⊆ Y₀`. -/
theorem galvin_finset_of_exists_isRamsey
    (hram : ∃ lam : Cardinal.{0}, lam.IsRamsey)
    {X : Set ℝ} (hX : ¬ X.Countable) {l : ℕ} (c : {s : Finset X // s.card = 2} → Fin l) :
    ∃ Y₀ : Set X, Nonempty (Y₀ ≃ₜ ℚ) ∧
      Nonempty ((Subtype.val '' Y₀ : Set ℝ) ≃ₜ ℚ) ∧ ∃ i j : Fin l,
        ∀ s : {s : Finset X // s.card = 2}, (s.1 : Set X) ⊆ Y₀ → c s = i ∨ c s = j := by
  obtain ⟨P, _, _, t, ht⟩ := exists_isNiceTo_of_exists_isRamsey hram
  exact galvin_finset_of_isNiceTo ht hX c

end MainTheoremFromRamsey

end Papers.arxiv_2307_07369
