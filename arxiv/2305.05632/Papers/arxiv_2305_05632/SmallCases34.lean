module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benedek Kovács, Zoltán Lóránt Nagy,
   "Avoiding intersections of given size in finite affine spaces AG(n,2)", arXiv:2305.05632v3,
   https://arxiv.org/abs/2305.05632, DOI: https://doi.org/10.1016/j.jcta.2024.105959. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_05632.SmallCases
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.LinearAlgebra.AffineSpace.Independent
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.Dimension.RankNullity

/-!
# Forcing Spectrum for $[3, 4]$-Flats and Non-Constancy of Half-Flat Thresholds

This module determines $\mathrm{Sp}(n; 3, 4) = [4, 2^n - 4]$ for all $n \ge 3$ in
$\mathrm{AG}(n, 2)$ and formalizes the general-position remark showing that for $k \ge 4$, no
dimension-independent constant $C$ forces $[n, C]_2 \to [k, 2^{k-1}]$ across all $n \ge k$.

All proofs rely solely on standard Lean axioms.

## Main declarations

* `Papers.arxiv_2305_05632.forcingSpectrum_three_four`: $\mathrm{Sp}(n; 3, 4) = [4, 2^n - 4]$ for
  $n \ge 3$.
* `Papers.arxiv_2305_05632.exists_general_position_finset`: $C$-element $(k, k + 1)$-subspace
  evasive set in general position in $\mathbb{F}_2^n$ ($C \le n + 1$).
* `Papers.arxiv_2305_05632.not_isForcing_half_flat_of_le`,
  `Papers.arxiv_2305_05632.not_exists_const_forcing_half_flat`,
  `Papers.arxiv_2305_05632.not_forall_isForcing_half_flat_of_four_le`: refutation of a constant
  threshold for $[k, 2^{k-1}]$-flats when $k \ge 4$.

## Source correspondence

* Proposition 2.9 (`main.tex`, lines 326–339):
  `forcingSpectrum_three_four`.
* Remark 2.10 (`main.tex`, lines 341–343):
  `exists_general_position_finset`, `not_isForcing_half_flat_of_le`,
  `not_exists_const_forcing_half_flat`, `not_forall_isForcing_half_flat_of_four_le`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2305_05632

/-! ### Characteristic-$2$ Affine and Subspace Helpers -/

private theorem zmod2_cases (c : ZMod 2) : c = 0 ∨ c = 1 :=
  match c with | 0 => .inl rfl | 1 => .inr rfl

private theorem char2_add_self {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] (x : V) :
    x + x = 0 := by
  calc x + x = (1 : ZMod 2) • x + (1 : ZMod 2) • x := by simp
    _ = ((1 : ZMod 2) + 1) • x := (add_smul 1 1 x).symm
    _ = 0 := by rw [show (1 : ZMod 2) + 1 = 0 by decide, zero_smul]

private theorem char2_sub_eq_add {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] (x y : V) :
    x - y = x + y := by
  rw [sub_eq_add_neg, (eq_neg_iff_add_eq_zero.mpr (char2_add_self y)).symm]

private theorem char2_add_eq_zero_iff {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    {x y : V} : x + y = 0 ↔ x = y := by
  rw [← char2_sub_eq_add, sub_eq_zero]

private theorem add_eq_iff_eq_add_zmod2 {n : ℕ} {x y c : Fin n → ZMod 2} :
    y + x = c ↔ y = x + c := by
  constructor <;> intro h
  · calc y = (x + x) + y := by rw [char2_add_self, zero_add]
      _ = x + (y + x) := by abel
      _ = x + c := by rw [h]
  · subst h; calc x + c + x = (x + x) + c := by abel
      _ = c := by rw [char2_add_self, zero_add]

private theorem mem_span_singleton_zmod2 {n : ℕ} {v y : Fin n → ZMod 2} :
    y ∈ Submodule.span (ZMod 2) ({v} : Set (Fin n → ZMod 2)) ↔ y = 0 ∨ y = v := by
  rw [Submodule.mem_span_singleton]
  refine ⟨fun ⟨c, hc⟩ ↦ by rcases zmod2_cases c with rfl | rfl <;> simp [← hc], fun h ↦ ?_⟩
  rcases h with rfl | rfl
  · exact ⟨0, zero_smul _ _⟩
  · exact ⟨1, one_smul _ _⟩

private theorem linearIndependent_pair_zmod2 {n : ℕ} {a b : Fin n → ZMod 2}
    (ha : a ≠ 0) (hb : b ≠ 0) (hab : a ≠ b) : LinearIndependent (ZMod 2) ![a, b] := by
  rw [Fintype.linearIndependent_iff]
  intro g hg i
  rw [Fin.sum_univ_two] at hg
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hg
  rcases zmod2_cases (g 0) with h0 | h0 <;> rcases zmod2_cases (g 1) with h1 | h1
  · fin_cases i <;> assumption
  · rw [h0, h1, zero_smul, one_smul, zero_add] at hg; exact absurd hg hb
  · rw [h0, h1, one_smul, zero_smul, add_zero] at hg; exact absurd hg ha
  · rw [h0, h1, one_smul, one_smul] at hg; exact absurd (char2_add_eq_zero_iff.mp hg) hab

private theorem finrank_span_pair_zmod2 {n : ℕ} {a b : Fin n → ZMod 2}
    (ha : a ≠ 0) (hb : b ≠ 0) (hab : a ≠ b) :
    Module.finrank (ZMod 2) (Submodule.span (ZMod 2) ({a, b} : Set (Fin n → ZMod 2))) = 2 := by
  have hrange : Set.range ![a, b] = ({a, b} : Set (Fin n → ZMod 2)) := by ext z; simp [or_comm]
  rw [← hrange, finrank_span_eq_card (linearIndependent_pair_zmod2 ha hb hab), Fintype.card_fin]

private theorem mem_span_pair_zmod2 {n : ℕ} {a b y : Fin n → ZMod 2} :
    y ∈ Submodule.span (ZMod 2) ({a, b} : Set (Fin n → ZMod 2)) ↔
      y = 0 ∨ y = a ∨ y = b ∨ y = a + b := by
  rw [Submodule.mem_span_pair]
  constructor
  · rintro ⟨c, d, rfl⟩
    rcases zmod2_cases c with rfl | rfl <;> rcases zmod2_cases d with rfl | rfl <;> simp
  · rintro (rfl | rfl | rfl | rfl)
    · exact ⟨0, 0, by simp⟩
    · exact ⟨1, 0, by simp⟩
    · exact ⟨0, 1, by simp⟩
    · exact ⟨1, 1, by simp⟩

private theorem mem_cosetFlat_span_pair {n : ℕ} {a b x y : Fin n → ZMod 2} :
    y ∈ cosetFlat (Submodule.span (ZMod 2) ({a, b} : Set (Fin n → ZMod 2))) x ↔
      y = x ∨ y = x + a ∨ y = x + b ∨ y = x + a + b := by
  rw [mem_cosetFlat_iff, mem_span_pair_zmod2, char2_sub_eq_add]
  simp only [add_eq_iff_eq_add_zmod2, add_zero, add_assoc]

private theorem exists_basis_of_finrank_two {n : ℕ}
    {W : Submodule (ZMod 2) (Fin n → ZMod 2)} (hW : Module.finrank (ZMod 2) W = 2) :
    ∃ a b : Fin n → ZMod 2, a ≠ 0 ∧ b ≠ 0 ∧ a ≠ b ∧
      W = Submodule.span (ZMod 2) ({a, b} : Set (Fin n → ZMod 2)) := by
  let B := Module.finBasisOfFinrankEq (ZMod 2) W hW
  let a : Fin n → ZMod 2 := B 0
  let b : Fin n → ZMod 2 := B 1
  have ha0 : a ≠ 0 := fun h ↦ B.ne_zero 0 (Subtype.ext h)
  have hb0 : b ≠ 0 := fun h ↦ B.ne_zero 1 (Subtype.ext h)
  have hab : a ≠ b := fun h ↦ absurd (B.injective (Subtype.ext h)) (by decide)
  refine ⟨a, b, ha0, hb0, hab, (Submodule.eq_of_le_of_finrank_eq ?_ ?_).symm⟩
  · rw [Submodule.span_le]; rintro z (rfl | rfl) <;> [exact (B 0).2; exact (B 1).2]
  · rw [hW, finrank_span_pair_zmod2 ha0 hb0 hab]

private theorem exists_isKFlat_succ_join_parallel {n d : ℕ}
    {W : Submodule (ZMod 2) (Fin n → ZMod 2)} (hW : Module.finrank (ZMod 2) W = d)
    (S : Finset (Fin n → ZMod 2)) {A₁ A₂ : AffineSubspace (ZMod 2) (Fin n → ZMod 2)}
    (hne₁ : A₁ ≠ ⊥) (hdir₁ : A₁.direction = W)
    (hne₂ : A₂ ≠ ⊥) (hdir₂ : A₂.direction = W) (hne₁₂ : A₁ ≠ A₂) :
    ∃ H : AffineSubspace (ZMod 2) (Fin n → ZMod 2),
      IsKFlat (ZMod 2) (d + 1) H ∧
        (flatInter S H).card = (flatInter S A₁).card + (flatInter S A₂).card := by
  obtain ⟨x, hx⟩ := (AffineSubspace.nonempty_iff_ne_bot A₁).mpr hne₁
  obtain ⟨y, hy⟩ := (AffineSubspace.nonempty_iff_ne_bot A₂).mpr hne₂
  have hA₁ : A₁ = cosetFlat W x := (hdir₁ ▸ cosetFlat_direction_eq hx).symm
  have hA₂ : A₂ = cosetFlat W y := (hdir₂ ▸ cosetFlat_direction_eq hy).symm
  let v := y - x
  have hvW : v ∉ W := fun hmem ↦ hne₁₂ (by
    rw [hA₁, hA₂, cosetFlat_eq_iff, char2_sub_eq_add]
    dsimp [v] at hmem; rw [char2_sub_eq_add, add_comm] at hmem; exact hmem)
  have hv0 : v ≠ 0 := fun h0 ↦ hvW (h0 ▸ W.zero_mem)
  let L := Submodule.span (ZMod 2) ({v} : Set (Fin n → ZMod 2))
  have hinf : W ⊓ L = ⊥ := by
    rw [eq_bot_iff]; intro z hz
    exact (Submodule.mem_bot (ZMod 2)).mpr
      ((mem_span_singleton_zmod2.mp hz.2).resolve_right (fun hzv ↦ hvW (hzv ▸ hz.1)))
  have hdim : Module.finrank (ZMod 2) ↥(W ⊔ L) = d + 1 := by
    have hsup := Submodule.finrank_sup_add_finrank_inf_eq W L
    rw [hinf, finrank_bot, add_zero, hW, finrank_span_singleton hv0] at hsup; exact hsup
  refine ⟨cosetFlat (W ⊔ L) x, isKFlat_cosetFlat_iff.mpr hdim, ?_⟩
  have hdisj : Disjoint (flatInter S A₁) (flatInter S A₂) := by
    rw [Finset.disjoint_left]; intro z hz₁ hz₂
    exact hne₁₂ ((hdir₁ ▸ cosetFlat_direction_eq (mem_flatInter.mp hz₁).2).symm.trans
      (hdir₂ ▸ cosetFlat_direction_eq (mem_flatInter.mp hz₂).2))
  have hunion : flatInter S (cosetFlat (W ⊔ L) x) = flatInter S A₁ ∪ flatInter S A₂ := by
    ext z; rw [Finset.mem_union, mem_flatInter, mem_flatInter, mem_flatInter, hA₁, hA₂,
      mem_cosetFlat_iff, mem_cosetFlat_iff, mem_cosetFlat_iff, Submodule.mem_sup]
    constructor
    · rintro ⟨hzS, w, hw, u, huL, hwuz⟩
      rcases mem_span_singleton_zmod2.mp huL with rfl | rfl
      · rw [add_zero] at hwuz; exact .inl ⟨hzS, hwuz ▸ hw⟩
      · right; refine ⟨hzS, ?_⟩
        have heq : z - y = w := by
          dsimp [v] at hwuz
          calc z - y = (z - x) - (y - x) := by abel
            _ = (w + (y - x)) - (y - x) := by rw [← hwuz]
            _ = w := by abel
        rwa [heq]
    · rintro (⟨hzS, hzx⟩ | ⟨hzS, hzy⟩)
      · exact ⟨hzS, z - x, hzx, 0, L.zero_mem, add_zero _⟩
      · exact ⟨hzS, z - y, hzy, v, Submodule.subset_span (Set.mem_singleton v), by dsimp [v]; abel⟩
  rw [hunion, Finset.card_union_of_disjoint hdisj]

private theorem exists_isKFlat_superset_finset_le {F : Type*} [Field F] {n k : ℕ}
    (hkn : k ≤ n) {B : Finset (Fin n → F)} (hB_ne : B.Nonempty) (hB_le : B.card ≤ k + 1) :
    ∃ H : AffineSubspace F (Fin n → F), IsKFlat F k H ∧ ∀ x ∈ B, x ∈ H := by
  classical
  obtain ⟨x₀, hx₀⟩ := hB_ne
  let D : Finset (Fin n → F) := (B.erase x₀).image (· - x₀)
  let W : Submodule F (Fin n → F) := Submodule.span F (D : Set (Fin n → F))
  have hdim : Module.finrank F W ≤ k := by
    have h1 : Module.finrank F W ≤ D.card := finrank_span_finset_le_card D
    have h2 : D.card ≤ (B.erase x₀).card := Finset.card_image_le
    have h3 : (B.erase x₀).card = B.card - 1 := Finset.card_erase_of_mem hx₀
    omega
  obtain ⟨H, hH, hle⟩ :=
    exists_isKFlat_superset (cosetFlat_ne_bot W x₀) (by rw [cosetFlat_direction]; exact hdim) hkn
  refine ⟨H, hH, fun x hx ↦ hle ?_⟩
  rw [mem_cosetFlat_iff]
  by_cases hxx₀ : x = x₀
  · subst hxx₀; simp
  · exact Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image.mpr
      ⟨x, Finset.mem_erase.mpr ⟨hxx₀, hx⟩, rfl⟩))

/-! ### Structure of $[3, 4]$-Free Subsets and Spectrum $\mathrm{Sp}(n; 3, 4)$ -/

private theorem exists_two_three_flat_of_no_two_four_flat {n : ℕ}
    {S : Finset (Fin n → ZMod 2)} (hS : 3 ≤ S.card)
    (hno24 : ∀ H : AffineSubspace (ZMod 2) (Fin n → ZMod 2),
      IsKFlat (ZMod 2) 2 H → (flatInter S H).card ≠ 4) :
    ∃ H : AffineSubspace (ZMod 2) (Fin n → ZMod 2),
      IsKFlat (ZMod 2) 2 H ∧ (flatInter S H).card = 3 := by
  obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp (by omega : 1 < S.card)
  have hsdiff_pos : 0 < (S \ {x, y}).card := by
    have hle := Finset.le_card_sdiff {x, y} S
    have hp : ({x, y} : Finset (Fin n → ZMod 2)).card = 2 := Finset.card_pair hxy
    omega
  obtain ⟨z, hz_mem⟩ := Finset.card_pos.mp hsdiff_pos
  rw [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or] at hz_mem
  obtain ⟨hz, hzx, hzy⟩ := hz_mem
  have hxz : x ≠ z := Ne.symm hzx
  let a := x + y; let b := x + z
  have ha0 : a ≠ 0 := fun h0 ↦ hxy (char2_add_eq_zero_iff.mp h0)
  have hb0 : b ≠ 0 := fun h0 ↦ hxz (char2_add_eq_zero_iff.mp h0)
  have hab : a ≠ b := fun h0 ↦ hzy (add_left_cancel h0).symm
  let H := cosetFlat (Submodule.span (ZMod 2) ({a, b} : Set (Fin n → ZMod 2))) x
  have hH : IsKFlat (ZMod 2) 2 H :=
    isKFlat_cosetFlat_iff.mpr (finrank_span_pair_zmod2 ha0 hb0 hab)
  have hxa : x + a = y := by dsimp [a]; rw [← add_assoc, char2_add_self, zero_add]
  have hxb : x + b = z := by dsimp [b]; rw [← add_assoc, char2_add_self, zero_add]
  have hsub3 : {x, y, z} ⊆ flatInter S H := by
    intro u hu; rw [mem_flatInter, mem_cosetFlat_span_pair]
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with rfl | rfl | rfl
    · exact ⟨hx, .inl rfl⟩
    · exact ⟨hy, .inr (.inl hxa.symm)⟩
    · exact ⟨hz, .inr (.inr (.inl hxb.symm))⟩
  have hcard3 : ({x, y, z} : Finset (Fin n → ZMod 2)).card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [hxy, hxz]), Finset.card_pair (Ne.symm hzy)]
  have hge3 : 3 ≤ (flatInter S H).card := hcard3 ▸ Finset.card_le_card hsub3
  have hle4 : (flatInter S H).card ≤ 4 := by
    simpa [ZMod.card] using card_flatInter_le_pow S hH
  exact ⟨H, hH, by have := hno24 H hH; omega⟩

private theorem card_le_three_of_no_two_four_of_no_three_four {n : ℕ}
    {S : Finset (Fin n → ZMod 2)}
    (hno24 : ∀ H : AffineSubspace (ZMod 2) (Fin n → ZMod 2),
      IsKFlat (ZMod 2) 2 H → (flatInter S H).card ≠ 4)
    (hno34 : ∀ H : AffineSubspace (ZMod 2) (Fin n → ZMod 2),
      IsKFlat (ZMod 2) 3 H → (flatInter S H).card ≠ 4) :
    S.card ≤ 3 := by
  by_contra hgt
  obtain ⟨H, hH, hHcard⟩ := exists_two_three_flat_of_no_two_four_flat (by omega) hno24
  let W := H.direction
  have hW : Module.finrank (ZMod 2) W = 2 := hH.finrank_direction
  have hunivH : (flatInter Finset.univ H).card = 4 := by
    simpa [ZMod.card] using card_flatInter_univ_of_isKFlat hH
  have hsdiff : (flatInter Finset.univ H \ flatInter S H).card = 1 := by
    rw [Finset.card_sdiff_of_subset (flatInter_mono (Finset.subset_univ S) H), hunivH, hHcard]
  obtain ⟨w, hw_mem⟩ := Finset.card_pos.mp (hsdiff ▸ Nat.one_pos)
  rw [Finset.mem_sdiff, mem_flatInter, mem_flatInter] at hw_mem
  have hwH : w ∈ H := hw_mem.1.2
  have hwS : w ∉ S := fun h ↦ hw_mem.2 ⟨h, hwH⟩
  obtain ⟨a, b, ha0, hb0, hab, hW_span⟩ := exists_basis_of_finrank_two hW
  have hH_w : H = cosetFlat (Submodule.span (ZMod 2) ({a, b} : Set _)) w := by
    rw [← hW_span]; exact (cosetFlat_direction_eq hwH).symm
  let p₁ := w + a; let p₂ := w + b; let p₃ := w + a + b
  have hp₁H : p₁ ∈ H := by rw [hH_w, mem_cosetFlat_span_pair]; exact .inr (.inl rfl)
  have hp₂H : p₂ ∈ H := by rw [hH_w, mem_cosetFlat_span_pair]; exact .inr (.inr (.inl rfl))
  have hp₃H : p₃ ∈ H := by rw [hH_w, mem_cosetFlat_span_pair]; exact .inr (.inr (.inr rfl))
  have hmemS : ∀ {u}, u ∈ H → u ≠ w → u ∈ S := fun {u} huH huw ↦ by
    by_contra huS
    obtain ⟨z₀, hz₀⟩ := Finset.card_eq_one.mp hsdiff
    have hin : ∀ x, x ∈ H → x ∉ S → x = z₀ := fun x hxH hxS ↦ Finset.mem_singleton.mp
      (hz₀ ▸ Finset.mem_sdiff.mpr ⟨mem_flatInter.mpr ⟨Finset.mem_univ _, hxH⟩,
        fun h ↦ hxS (mem_flatInter.mp h).1⟩)
    exact huw ((hin u huH huS).trans (hin w hwH hwS).symm)
  have hp₁w : p₁ ≠ w := fun h ↦ ha0 (by simpa [p₁] using congrArg (w + ·) h)
  have hp₂w : p₂ ≠ w := fun h ↦ hb0 (by simpa [p₂] using congrArg (w + ·) h)
  have hp₃w : p₃ ≠ w := fun h ↦ by
    dsimp [p₃] at h; rw [add_assoc] at h
    exact hab (char2_add_eq_zero_iff.mp (add_left_cancel (h.trans (add_zero w).symm)))
  have hp12 : p₁ ≠ p₂ := fun h ↦ hab (add_left_cancel h)
  have hp13 : p₁ ≠ p₃ := fun h ↦ hb0 (by
    have h' : (w + a) + 0 = (w + a) + b := by dsimp [p₁, p₃] at h; rw [add_zero]; exact h
    exact (add_left_cancel h').symm)
  have hp23 : p₂ ≠ p₃ := fun h ↦ ha0 (add_left_cancel (by
    calc (w + b) + a = w + a + b := by abel
      _ = (w + b) + 0 := by rw [add_zero]; exact h.symm))
  have hSid : IsBinarySidon (S : Set (Fin n → ZMod 2)) := by
    by_contra hnot
    obtain ⟨K, hK, hKcard⟩ := (exists_two_four_flat_iff_not_isBinarySidon S).mpr hnot
    exact hno24 K hK hKcard
  have hS_sub_H : S ⊆ flatInter S H := by
    intro s hs; refine mem_flatInter.mpr ⟨hs, ?_⟩
    let H' := cosetFlat W s
    by_cases hHH' : H' = H
    · rw [← hHH']; exact self_mem_cosetFlat W s
    · exfalso
      have hne1 : (flatInter S H').card ≠ 1 := fun hc1 ↦ by
        obtain ⟨K, hK, hKcard⟩ := exists_isKFlat_succ_join_parallel hW S hH.ne_bot rfl
          (cosetFlat_ne_bot W s) (cosetFlat_direction W s) (Ne.symm hHH')
        dsimp [H'] at hc1; exact hno34 K hK (by rw [hKcard, hHcard, hc1])
      have hge1 : 1 ≤ (flatInter S H').card :=
        Finset.card_pos.mpr ⟨s, mem_flatInter.mpr ⟨hs, self_mem_cosetFlat W s⟩⟩
      obtain ⟨u, hu, v, hv, huv⟩ := Finset.one_lt_card.mp (by omega : 2 ≤ (flatInter S H').card)
      rw [mem_flatInter] at hu hv
      have hu_not_H : u ∉ H := fun huH ↦ hHH'
        ((cosetFlat_direction W s ▸ cosetFlat_direction_eq hu.2).symm.trans
          (cosetFlat_direction_eq huH))
      have huvW : u + v ∈ W := by
        have heq : u + v = (u - s) - (v - s) := by
          rw [char2_sub_eq_add, char2_sub_eq_add, char2_sub_eq_add]
          calc u + v = u + (s + s) + v := by rw [char2_add_self, add_zero]
            _ = (u + s) + (v + s) := by abel
        rw [heq]; exact W.sub_mem (mem_cosetFlat_iff.mp hu.2) (mem_cosetFlat_iff.mp hv.2)
      have step : ∀ p q, p ∈ S → q ∈ S → p ∈ H → q ∈ H → p ≠ q → u + v = p + q → False :=
        fun p q hpS hqS hpH hqH hpq hsum ↦ by
          have hset := isBinarySidon_iff.mp hSid hu.1 hv.1 hpS hqS huv hpq hsum
          rcases (hset ▸ Set.mem_insert u _) with rfl | huq
          · exact hu_not_H hpH
          · rw [Set.mem_singleton_iff] at huq; exact hu_not_H (huq ▸ hqH)
      rw [hW_span, mem_span_pair_zmod2] at huvW
      rcases huvW with h0 | ha_eq | hb_eq | hab_eq
      · exact huv (char2_add_eq_zero_iff.mp h0)
      · exact step p₂ p₃ (hmemS hp₂H hp₂w) (hmemS hp₃H hp₃w) hp₂H hp₃H hp23 (by
          rw [ha_eq]; dsimp [p₂, p₃]
          calc a = (w + w) + (b + b) + a := by rw [char2_add_self, char2_add_self]; simp
            _ = (w + b) + (w + a + b) := by abel)
      · exact step p₁ p₃ (hmemS hp₁H hp₁w) (hmemS hp₃H hp₃w) hp₁H hp₃H hp13 (by
          rw [hb_eq]; dsimp [p₁, p₃]
          calc b = (w + w) + (a + a) + b := by rw [char2_add_self, char2_add_self]; simp
            _ = (w + a) + (w + a + b) := by abel)
      · exact step p₁ p₂ (hmemS hp₁H hp₁w) (hmemS hp₂H hp₂w) hp₁H hp₂H hp12 (by
          rw [hab_eq]; dsimp [p₁, p₂]
          calc a + b = (w + w) + (a + b) := by rw [char2_add_self, zero_add]
            _ = (w + a) + (w + b) := by abel)
  exact absurd ((Finset.card_le_card hS_sub_H).trans_eq hHcard) (by omega)

private theorem isForcing_three_four_of_le {n m : ℕ}
    (hm4 : 4 ≤ m) (hm_le : m ≤ 2 ^ (n - 2) - 1) : IsForcing (ZMod 2) n m 3 4 := by
  classical
  rw [isForcing_iff]; intro S hScard; by_contra hno34; push Not at hno34
  have hex24 : ∃ H : AffineSubspace (ZMod 2) (Fin n → ZMod 2),
      IsKFlat (ZMod 2) 2 H ∧ (flatInter S H).card = 4 := by
    by_contra hno24; push Not at hno24
    have := card_le_three_of_no_two_four_of_no_three_four hno24 hno34; omega
  obtain ⟨H, hH, hHcard⟩ := hex24
  let W := H.direction
  have hW : Module.finrank (ZMod 2) W = 2 := hH.finrank_direction
  have h0_ge := parallelFlatCount_zero_ge W S
  rw [hW, hScard] at h0_ge
  have h0_pos : 0 < parallelFlatCount W 0 S := by omega
  rw [parallelFlatCount_def] at h0_pos
  obtain ⟨A₀, hA₀⟩ := Finset.card_pos.mp h0_pos
  rw [Finset.mem_filter] at hA₀
  have hne : H ≠ A₀ := fun heq ↦ by subst heq; omega
  obtain ⟨K, hK, hKcard⟩ := exists_isKFlat_succ_join_parallel hW S hH.ne_bot rfl
    hA₀.2.1 hA₀.2.2.1 hne
  exact hno34 K hK (by omega)

/-! ### Base Cases $n = 3$ and $n = 4$ -/

private def dotProductLinear {n : ℕ} (a : Fin n → ZMod 2) :
    (Fin n → ZMod 2) →ₗ[ZMod 2] ZMod 2 where
  toFun x := dotProduct a x
  map_add' x y := dotProduct_add a x y
  map_smul' c x := by simp [dotProduct_smul]

private theorem finrank_ker_dotProductLinear {n : ℕ} {a : Fin n → ZMod 2} (ha : a ≠ 0) :
    Module.finrank (ZMod 2) (LinearMap.ker (dotProductLinear a)) = n - 1 := by
  have hex : ∃ i : Fin n, a i ≠ 0 := by
    by_contra hall; push Not at hall; exact ha (funext hall)
  obtain ⟨i, hi⟩ := hex
  have hrange : LinearMap.range (dotProductLinear a) = ⊤ := by
    rw [LinearMap.range_eq_top]; intro c
    let v : Fin n → ZMod 2 := Pi.single i (c * (a i)⁻¹)
    refine ⟨v, ?_⟩
    change ∑ j : Fin n, a j * v j = c
    rw [Fintype.sum_eq_single i fun j hj ↦ by simp [v, hj]]
    simp only [v, Pi.single_eq_same]
    calc a i * (c * (a i)⁻¹) = c * (a i * (a i)⁻¹) := by ring
      _ = c := by rw [mul_inv_cancel₀ hi, mul_one]
  have hnull := LinearMap.finrank_range_add_finrank_ker (dotProductLinear a)
  rw [hrange, finrank_top, Module.finrank_self, Module.finrank_fin_fun] at hnull; omega

private theorem walsh_four_avoid_three_four {m : ℕ} {S : Finset (Fin 4 → ZMod 2)}
    (hScard : S.card = m)
    (hno34 : ∀ H : AffineSubspace (ZMod 2) (Fin 4 → ZMod 2),
      IsKFlat (ZMod 2) 3 H → (flatInter S H).card ≠ 4) :
    (∀ a ∈ Finset.univ.erase (0 : Fin 4 → ZMod 2),
      let c := (S.filter (fun x ↦ dotProduct a x = 0)).card
      c ≤ m ∧ c ≠ 4 ∧ m - c ≠ 4) ∧
    ∑ a ∈ Finset.univ.erase (0 : Fin 4 → ZMod 2),
      (2 * ((S.filter (fun x ↦ dotProduct a x = 0)).card : ℤ) - (m : ℤ)) ^ 2 =
      (m : ℤ) * (16 - (m : ℤ)) := by
  refine ⟨fun a ha ↦ ?_, by simpa [hScard] using sum_walsh_sq_eq S⟩
  have ha0 : a ≠ 0 := Finset.ne_of_mem_erase ha
  have hle : (S.filter (fun x ↦ dotProduct a x = 0)).card ≤ m :=
    (Finset.card_filter_le S _).trans_eq hScard
  have hne4 : (S.filter (fun x ↦ dotProduct a x = 0)).card ≠ 4 := fun hc4 ↦ by
    let K := cosetFlat (LinearMap.ker (dotProductLinear a)) 0
    have hK : IsKFlat (ZMod 2) 3 K := isKFlat_cosetFlat_iff.mpr (finrank_ker_dotProductLinear ha0)
    have heq : flatInter S K = S.filter (fun x ↦ dotProduct a x = 0) := by
      ext x; simp [K, mem_cosetFlat_iff, dotProductLinear]
    exact hno34 K hK (heq ▸ hc4)
  have hex : ∃ i : Fin 4, a i ≠ 0 := by
    by_contra hall; push Not at hall; exact ha0 (funext hall)
  obtain ⟨i, hi⟩ := hex
  have hai : a i = 1 := (zmod2_cases (a i)).resolve_left hi
  let x₁ : Fin 4 → ZMod 2 := Pi.single i 1
  have hdot1 : dotProduct a x₁ = 1 := by
    change ∑ j : Fin 4, a j * x₁ j = 1
    rw [Fintype.sum_eq_single i fun j hj ↦ by simp [x₁, hj]]; simp [x₁, hai]
  let K₁ := cosetFlat (LinearMap.ker (dotProductLinear a)) x₁
  have hK₁ : IsKFlat (ZMod 2) 3 K₁ := isKFlat_cosetFlat_iff.mpr (finrank_ker_dotProductLinear ha0)
  have heq₁ : flatInter S K₁ = S.filter (fun x ↦ ¬ dotProduct a x = 0) := by
    ext x
    simp only [K₁, mem_flatInter, mem_cosetFlat_iff, LinearMap.mem_ker, dotProductLinear,
      LinearMap.coe_mk, AddHom.coe_mk, dotProduct_sub, hdot1, Finset.mem_filter]
    refine and_congr_right fun _ ↦ ?_
    rcases zmod2_cases (dotProduct a x) with hx | hx <;> rw [hx] <;> decide
  have hsum_c := Finset.card_filter_add_card_filter_not (s := S) (p := fun x ↦ dotProduct a x = 0)
  rw [hScard, ← heq₁] at hsum_c
  exact ⟨hle, hne4, fun hsub ↦ hno34 K₁ hK₁ (by omega)⟩

private theorem isForcing_three_four_four {m : ℕ} (hm4 : 4 ≤ m) (hm12 : m ≤ 12) :
    IsForcing (ZMod 2) 4 m 3 4 := by
  let U : Finset (Fin 4 → ZMod 2) := Finset.univ.erase 0
  have hUcard : U.card = 15 := by simp [U]
  have hm_ge : ∀ k ∈ ({4, 5, 6, 7, 8} : Finset ℕ), IsForcing (ZMod 2) 4 k 3 4 := by
    intro k hk; simp only [Finset.mem_insert, Finset.mem_singleton] at hk
    rcases hk with rfl | rfl | rfl | rfl | rfl
    · rw [isForcing_iff]; intro S hScard
      obtain ⟨H, hH, hSH⟩ := exists_isKFlat_superset_finset_le (by omega : 3 ≤ 4)
        (Finset.card_pos.mp (by omega : 0 < S.card)) (by omega)
      have hinter : flatInter S H = S := by
        ext x; rw [mem_flatInter]; exact ⟨fun h ↦ h.1, fun hx ↦ ⟨hx, hSH x hx⟩⟩
      exact ⟨H, hH, by rw [hinter, hScard]⟩
    · rw [isForcing_iff]; intro S hScard; by_contra hno34; push Not at hno34
      obtain ⟨hb, hsum⟩ := walsh_four_avoid_three_four hScard hno34
      let f : (Fin 4 → ZMod 2) → ℤ :=
        fun a ↦ (2 * ((S.filter (fun x ↦ dotProduct a x = 0)).card : ℤ) - 5) ^ 2
      let r : (Fin 4 → ZMod 2) → ℤ := fun a ↦ if f a = 25 then 1 else 0
      have hc5 : ∀ c : ℕ, c ≤ 5 → c ≠ 4 → c ≠ 1 → (2 * (c : ℤ) - 5) ^ 2 =
          1 + 24 * (if (2 * (c : ℤ) - 5) ^ 2 = 25 then 1 else 0) :=
        fun c h1 h2 h3 ↦ by interval_cases c <;> simp_all
      have hsplit : ∀ a ∈ U, f a = 1 + 24 * r a := fun a ha ↦ by
        obtain ⟨hle, h1, h2⟩ := hb a ha; exact hc5 _ hle h1 (by omega)
      have h55 : ∑ a ∈ U, f a = 15 + 24 * ∑ a ∈ U, r a := by
        rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib, Finset.sum_const, hUcard,
          ← Finset.mul_sum]; norm_num
      have h55' : ∑ a ∈ U, f a = 55 := by simpa [U, f] using hsum
      omega
    · rw [isForcing_iff]; intro S hScard; by_contra hno34; push Not at hno34
      obtain ⟨hb, hsum⟩ := walsh_four_avoid_three_four hScard hno34
      let f : (Fin 4 → ZMod 2) → ℤ :=
        fun a ↦ (2 * ((S.filter (fun x ↦ dotProduct a x = 0)).card : ℤ) - 6) ^ 2
      let q : (Fin 4 → ZMod 2) → ℤ := fun a ↦ if f a = 16 then 1 else 0
      let r : (Fin 4 → ZMod 2) → ℤ := fun a ↦ if f a = 36 then 1 else 0
      have hc6 : ∀ c : ℕ, c ≤ 6 → c ≠ 4 → c ≠ 2 →
          (2 * (c : ℤ) - 6) ^ 2 = 16 * (if (2 * (c : ℤ) - 6) ^ 2 = 16 then 1 else 0) +
            36 * (if (2 * (c : ℤ) - 6) ^ 2 = 36 then 1 else 0) :=
        fun c h1 h2 h3 ↦ by interval_cases c <;> simp_all
      have hsplit : ∀ a ∈ U, f a = 16 * q a + 36 * r a := fun a ha ↦ by
        obtain ⟨hle, h1, h2⟩ := hb a ha; exact hc6 _ hle h1 (by omega)
      have hqr : ∑ a ∈ U, f a = 16 * ∑ a ∈ U, q a + 36 * ∑ a ∈ U, r a := by
        rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      have hr0 : 0 ≤ ∑ a ∈ U, r a :=
        Finset.sum_nonneg fun a _ ↦ by dsimp [r]; split_ifs <;> norm_num
      have hq0 : 0 ≤ ∑ a ∈ U, q a :=
        Finset.sum_nonneg fun a _ ↦ by dsimp [q]; split_ifs <;> norm_num
      have h60 : ∑ a ∈ U, f a = 60 := by simpa [U, f] using hsum
      omega
    · rw [isForcing_iff]; intro S hScard; by_contra hno34; push Not at hno34
      obtain ⟨hb, hsum⟩ := walsh_four_avoid_three_four hScard hno34
      let f : (Fin 4 → ZMod 2) → ℤ :=
        fun a ↦ (2 * ((S.filter (fun x ↦ dotProduct a x = 0)).card : ℤ) - 7) ^ 2
      have hc7 : ∀ c : ℕ, c ≤ 7 → c ≠ 4 → c ≠ 3 → 9 ≤ (2 * (c : ℤ) - 7) ^ 2 :=
        fun c h1 h2 h3 ↦ by interval_cases c <;> simp_all
      have hge9 : ∀ a ∈ U, 9 ≤ f a := fun a ha ↦ by
        obtain ⟨hle, h1, h2⟩ := hb a ha; exact hc7 _ hle h1 (by omega)
      have hle_sum : 15 * 9 ≤ ∑ a ∈ U, f a :=
        (show (15 * 9 : ℤ) = ∑ _a ∈ U, (9 : ℤ) by rw [Finset.sum_const, hUcard]; norm_num) ▸
          Finset.sum_le_sum hge9
      have h63 : ∑ a ∈ U, f a = 63 := by simpa [U, f] using hsum
      omega
    · rw [isForcing_iff]; intro S hScard; by_contra hno34; push Not at hno34
      obtain ⟨hb, hsum⟩ := walsh_four_avoid_three_four hScard hno34
      let f : (Fin 4 → ZMod 2) → ℤ :=
        fun a ↦ (2 * ((S.filter (fun x ↦ dotProduct a x = 0)).card : ℤ) - 8) ^ 2
      have hc8 : ∀ c : ℕ, c ≤ 8 → c ≠ 4 →
          (2 * (c : ℤ) - 8) ^ 2 = 4 ∨ 16 ≤ (2 * (c : ℤ) - 8) ^ 2 :=
        fun c h1 h2 ↦ by interval_cases c <;> simp_all
      have hge4 : ∀ a ∈ U, 4 ≤ f a := fun a ha ↦ by
        obtain ⟨hle, h1, _⟩ := hb a ha; rcases hc8 _ hle h1 with h | h <;> dsimp [f] <;> omega
      have h64 : ∑ a ∈ U, f a = 64 := by simpa [U, f] using hsum
      by_cases hall4 : ∀ a ∈ U, f a = 4
      · have h60 : ∑ a ∈ U, f a = 60 := by
          rw [Finset.sum_congr rfl hall4, Finset.sum_const, hUcard]; norm_num
        omega
      · push Not at hall4; obtain ⟨a₀, ha₀, hne4⟩ := hall4
        obtain ⟨hle, h1, _⟩ := hb a₀ ha₀
        have hge16 : 16 ≤ f a₀ := (hc8 _ hle h1).resolve_left hne4
        have hrest : 14 * 4 ≤ ∑ a ∈ U.erase a₀, f a :=
          (show (14 * 4 : ℤ) = ∑ _a ∈ U.erase a₀, (4 : ℤ) by
            rw [Finset.sum_const, Finset.card_erase_of_mem ha₀, hUcard]; norm_num) ▸
            Finset.sum_le_sum fun a ha ↦ hge4 a (Finset.mem_of_mem_erase ha)
        have hsplit := Finset.add_sum_erase U f ha₀
        omega
  by_cases hm8 : m ≤ 8
  · exact hm_ge m (by simp; omega)
  · have hcompl := isForcing_compl_iff (n := 4) (m := m) (k := 3) (t := 4)
      (by omega : m ≤ 2 ^ 4) (by decide : 4 ≤ 2 ^ 3)
    rw [show 2 ^ 4 - m = 16 - m by rfl, show 2 ^ 3 - 4 = 4 by decide] at hcompl
    exact hcompl.mpr (hm_ge (16 - m) (by simp; omega))

/-! ### Hyperplane Partition and Inductive Step for $n \ge 5$ -/

private theorem partition_hyperplane_coset {n : ℕ} (hn : 1 ≤ n)
    {H : Submodule (ZMod 2) (Fin n → ZMod 2)} (hH : Module.finrank (ZMod 2) H = n - 1) :
    ∃ x₀ : Fin n → ZMod 2, x₀ ∉ H ∧ ∀ S : Finset (Fin n → ZMod 2),
      (flatInter S (cosetFlat H 0)).card + (flatInter S (cosetFlat H x₀)).card = S.card := by
  have hne_top : H ≠ ⊤ := fun htop ↦ by
    have h1 := hH; rw [htop, finrank_top, Module.finrank_fin_fun] at h1; omega
  have hex : ∃ x₀ : Fin n → ZMod 2, x₀ ∉ H := by
    by_contra hall; push Not at hall; exact hne_top (eq_top_iff.mpr fun x _ ↦ hall x)
  obtain ⟨x₀, hx₀⟩ := hex
  let L := Submodule.span (ZMod 2) ({x₀} : Set (Fin n → ZMod 2))
  have hx₀0 : x₀ ≠ 0 := fun h0 ↦ hx₀ (h0 ▸ H.zero_mem)
  have hinf : H ⊓ L = ⊥ := by
    rw [eq_bot_iff]; intro z hz
    exact (Submodule.mem_bot (ZMod 2)).mpr
      ((mem_span_singleton_zmod2.mp hz.2).resolve_right (fun hzx ↦ hx₀ (hzx ▸ hz.1)))
  have hsup : H ⊔ L = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    have hdim := Submodule.finrank_sup_add_finrank_inf_eq H L
    rw [hinf, finrank_bot, add_zero, hH, finrank_span_singleton hx₀0] at hdim
    rw [Module.finrank_fin_fun]; omega
  refine ⟨x₀, hx₀, fun S ↦ ?_⟩
  have hdisj : Disjoint (flatInter S (cosetFlat H 0)) (flatInter S (cosetFlat H x₀)) := by
    rw [Finset.disjoint_left]; intro x hx₁ hx₂
    rw [mem_flatInter, mem_cosetFlat_iff] at hx₁ hx₂
    have heq : (x - 0) - (x - x₀) = x₀ := by abel
    exact hx₀ (heq ▸ H.sub_mem hx₁.2 hx₂.2)
  have hunion : flatInter S (cosetFlat H 0) ∪ flatInter S (cosetFlat H x₀) = S := by
    ext x; rw [Finset.mem_union, mem_flatInter, mem_flatInter, mem_cosetFlat_iff, mem_cosetFlat_iff]
    refine ⟨fun h ↦ by rcases h with h | h <;> exact h.1, fun hxS ↦ ?_⟩
    obtain ⟨h, hh, u, huL, hhu⟩ := Submodule.mem_sup.mp (hsup ▸ (Submodule.mem_top : x ∈ ⊤))
    rcases mem_span_singleton_zmod2.mp huL with rfl | rfl
    · exact .inl ⟨hxS, by rw [← hhu, add_zero, sub_zero]; exact hh⟩
    · exact .inr ⟨hxS, by rw [← hhu, add_sub_cancel_right]; exact hh⟩
  rw [← Finset.card_union_of_disjoint hdisj, hunion]

private theorem isForcing_three_four_step {n m : ℕ} (hn : 5 ≤ n)
    (ih : ∀ m' : ℕ, 4 ≤ m' → m' ≤ 2 ^ (n - 1) - 4 → IsForcing (ZMod 2) (n - 1) m' 3 4)
    (hm_lo : 2 ^ (n - 2) ≤ m) (hm_hi : m ≤ 2 ^ (n - 1)) :
    IsForcing (ZMod 2) n m 3 4 := by
  classical
  rw [isForcing_iff]; intro S hScard
  obtain ⟨H, hHdim, hlow, hupp⟩ := exists_hyperplane_balanced (by omega : 1 ≤ n) S
  obtain ⟨x₀, -, hpart⟩ := partition_hyperplane_coset (by omega : 1 ≤ n) hHdim
  have hA0_eq : H.toAffineSubspace = cosetFlat H 0 := by ext x; simp [mem_cosetFlat_iff]
  rw [hA0_eq] at hlow hupp
  have hpartS := hpart S; rw [hScard] at hpartS
  let m₁ := (flatInter S (cosetFlat H 0)).card
  let m₂ := (flatInter S (cosetFlat H x₀)).card
  have choose_half : ∃ v : Fin n → ZMod 2, m ≤ 2 * (flatInter S (cosetFlat H v)).card ∧
      ((flatInter S (cosetFlat H v)).card : ℝ) ≤ (m : ℝ) / 2 + Real.sqrt m / 2 := by
    by_cases h1 : m ≤ 2 * m₁
    · exact ⟨0, h1, by simpa [m₁, hScard] using hupp⟩
    · refine ⟨x₀, by omega, ?_⟩
      have hcast : (m₁ : ℝ) + (m₂ : ℝ) = (m : ℝ) := by exact_mod_cast hpartS
      change (m₂ : ℝ) ≤ (m : ℝ) / 2 + Real.sqrt m / 2
      rw [hScard] at hlow; linarith
  obtain ⟨v, hm'_lo2, hm'_hi_real⟩ := choose_half
  let A := cosetFlat H v
  let m' := (flatInter S A).card
  have hm4 : 4 ≤ m' := by
    have h8 : 2 ^ 3 ≤ 2 ^ (n - 2) := Nat.pow_le_pow_right (by omega) (by omega)
    have h2m' : m ≤ 2 * m' := hm'_lo2; omega
  have hm'_le_nat : m' ≤ 2 ^ (n - 1) - 4 := by
    have hpow_le : (m : ℝ) ≤ (2 ^ (n - 1) : ℝ) := by exact_mod_cast hm_hi
    have hsq_le : (2 ^ (n - 1) : ℝ) ≤ ((2 : ℝ) ^ (n - 2)) ^ 2 := by
      rw [← pow_mul]
      exact_mod_cast Nat.pow_le_pow_right (by omega) (by omega : n - 1 ≤ (n - 2) * 2)
    have hsqrt_le : Real.sqrt m ≤ (2 : ℝ) ^ (n - 2) :=
      (Real.sqrt_le_left (by positivity)).mpr (hpow_le.trans hsq_le)
    have h2n : (2 : ℝ) ^ (n - 1) = 2 * (2 : ℝ) ^ (n - 2) := by rw [← pow_succ']; congr 1; omega
    have h2n2 : (2 : ℝ) ^ (n - 2) = 2 * (2 : ℝ) ^ (n - 3) := by rw [← pow_succ']; congr 1; omega
    have hpow4 : (4 : ℝ) ≤ (2 : ℝ) ^ (n - 3) :=
      by exact_mod_cast (show 2 ^ 2 ≤ 2 ^ (n - 3) from Nat.pow_le_pow_right (by omega) (by omega))
    have hm'_real : (m' : ℝ) ≤ (2 ^ (n - 1) : ℝ) - 4 := by
      calc (m' : ℝ) ≤ (m : ℝ) / 2 + Real.sqrt m / 2 := hm'_hi_real
        _ ≤ (2 : ℝ) ^ (n - 1) / 2 + (2 : ℝ) ^ (n - 2) / 2 := by linarith
        _ = (2 : ℝ) ^ (n - 2) + (2 : ℝ) ^ (n - 3) := by rw [h2n, h2n2]; ring
        _ ≤ (2 : ℝ) ^ (n - 1) - 4 := by linarith
    have hm'_le_pow : m' + 4 ≤ 2 ^ (n - 1) := by
      exact_mod_cast (show ((m' + 4 : ℕ) : ℝ) ≤ ((2 ^ (n - 1) : ℕ) : ℝ) by push_cast; linarith)
    omega
  let e_lin : (Fin (n - 1) → ZMod 2) ≃ₗ[ZMod 2] H :=
    LinearEquiv.ofFinrankEq _ _ (by rw [Module.finrank_fin_fun, hHdim])
  let f_lin : (Fin (n - 1) → ZMod 2) →ₗ[ZMod 2] (Fin n → ZMod 2) :=
    H.subtype.comp e_lin.toLinearMap
  have hf_inj : Function.Injective f_lin := Subtype.coe_injective.comp e_lin.injective
  let f : (Fin (n - 1) → ZMod 2) →ᵃ[ZMod 2] (Fin n → ZMod 2) :=
    (AffineEquiv.constVAdd (ZMod 2) (Fin n → ZMod 2) v).toAffineMap.comp f_lin.toAffineMap
  have hf_aff_inj : Function.Injective f := fun y₁ y₂ h ↦
    hf_inj (add_left_cancel (show v + f_lin y₁ = v + f_lin y₂ from h))
  let S' : Finset (Fin (n - 1) → ZMod 2) := Finset.univ.filter (fun y ↦ f y ∈ S)
  have hS'_img : S'.image f = flatInter S A := by
    ext z
    simp only [S', Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, mem_flatInter]
    constructor
    · rintro ⟨y, hyS, rfl⟩; refine ⟨hyS, mem_cosetFlat_iff.mpr ?_⟩
      change (v + f_lin y) - v ∈ H; simp only [add_sub_cancel_left]; exact (e_lin y).2
    · rintro ⟨hzS, hzA⟩; rw [mem_cosetFlat_iff] at hzA
      have heq : f (e_lin.symm ⟨z - v, hzA⟩) = z := by
        change v + (e_lin (e_lin.symm ⟨z - v, hzA⟩) : Fin n → ZMod 2) = z; simp
      exact ⟨e_lin.symm ⟨z - v, hzA⟩, by rwa [heq], heq⟩
  have hS'_card : S'.card = m' := by rw [← Finset.card_image_of_injective S' hf_aff_inj, hS'_img]
  obtain ⟨K', hK', hK'card⟩ := isForcing_iff.mp (ih m' hm4 hm'_le_nat) S' hS'_card
  let K := K'.map f
  have hK : IsKFlat (ZMod 2) 3 K := by
    rw [isKFlat_iff]
    refine ⟨mt (AffineSubspace.map_eq_bot_iff (f := f)).mp hK'.ne_bot, ?_⟩
    rw [AffineSubspace.map_direction]
    change Module.finrank (ZMod 2) (K'.direction.map f_lin) = 3
    have hinj : Function.Injective (f_lin.domRestrict K'.direction) :=
      fun x y h ↦ Subtype.ext (hf_inj (by simpa using h))
    rw [← LinearMap.range_domRestrict K'.direction f_lin, LinearMap.finrank_range_of_inj hinj,
      hK'.finrank_direction]
  have hinter : flatInter S K = (flatInter S' K').image f := by
    ext z; simp only [K, mem_flatInter, Finset.mem_image, AffineSubspace.mem_map]
    exact ⟨fun ⟨hzS, y, hyK', hyz⟩ ↦ ⟨y, ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      hyz ▸ hzS⟩, hyK'⟩, hyz⟩,
      fun ⟨y, ⟨hyS', hyK'⟩, h⟩ ↦ h ▸ ⟨(Finset.mem_filter.mp hyS').2, y, hyK', rfl⟩⟩
  exact ⟨K, hK, by rw [hinter, Finset.card_image_of_injective _ hf_aff_inj, hK'card]⟩

private theorem isForcing_three_four_all {n : ℕ} (hn : 3 ≤ n) :
    ∀ {m : ℕ}, 4 ≤ m → m ≤ 2 ^ n - 4 → IsForcing (ZMod 2) n m 3 4 := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro m hm4 hm_le
    rcases eq_or_lt_of_le hn with rfl | hn4
    · have hm_eq : m = 4 := by omega
      subst hm_eq; rw [isForcing_iff]; intro S hScard
      refine ⟨⊤, isKFlat_iff.mpr ⟨(AffineSubspace.nonempty_iff_ne_bot _).mp ⟨0, trivial⟩,
        by rw [AffineSubspace.direction_top, finrank_top, Module.finrank_fin_fun]⟩, ?_⟩
      rwa [show flatInter S (⊤ : AffineSubspace (ZMod 2) (Fin 3 → ZMod 2)) = S by ext x; simp]
    · rcases eq_or_lt_of_le (by omega : 4 ≤ n) with rfl | hn5
      · exact isForcing_three_four_four hm4 (by omega)
      · have h2pow : 2 ^ n = 4 * 2 ^ (n - 2) := by
          rw [show n = 2 + (n - 2) by omega, pow_add]; norm_num
        have h2pow1 : 2 ^ (n - 1) = 2 * 2 ^ (n - 2) := by
          rw [show n - 1 = 1 + (n - 2) by omega, pow_add]; norm_num
        by_cases hm_small : m ≤ 2 ^ (n - 2) - 1
        · exact isForcing_three_four_of_le hm4 hm_small
        · by_cases hm_large : 3 * 2 ^ (n - 2) + 1 ≤ m
          · have hcompl := isForcing_compl_iff (n := n) (m := m) (k := 3) (t := 4)
              (by omega : m ≤ 2 ^ n) (by decide : 4 ≤ 2 ^ 3)
            rw [show 2 ^ 3 - 4 = 4 by decide] at hcompl
            exact hcompl.mpr (isForcing_three_four_of_le (by omega) (by omega))
          · have ih' : ∀ m', 4 ≤ m' → m' ≤ 2 ^ (n - 1) - 4 → IsForcing (ZMod 2) (n - 1) m' 3 4 :=
              fun m' h4 hle ↦ ih (n - 1) (by omega) (by omega) h4 hle
            by_cases hm_mid : m ≤ 2 ^ (n - 1)
            · exact isForcing_three_four_step hn5 ih' (by omega) hm_mid
            · have hcompl := isForcing_compl_iff (n := n) (m := m) (k := 3) (t := 4)
                (by omega : m ≤ 2 ^ n) (by decide : 4 ≤ 2 ^ 3)
              rw [show 2 ^ 3 - 4 = 4 by decide] at hcompl
              exact hcompl.mpr (isForcing_three_four_step hn5 ih' (by omega) (by omega))

/-- For $n \ge 3$, the spectrum of $4$-point intersections with $3$-flats in $\mathrm{AG}(n, 2)$
is $[4, 2^n - 4]$. -/
theorem forcingSpectrum_three_four {n : ℕ} (hn : 3 ≤ n) :
    forcingSpectrum (ZMod 2) n 3 4 = Finset.Icc 4 (2 ^ n - 4) := by
  have hpow : 8 ≤ 2 ^ n :=
    calc 8 = 2 ^ 3 := rfl
      _ ≤ 2 ^ n := Nat.pow_le_pow_right (by omega) hn
  have huniv : (Finset.univ : Finset (Fin n → ZMod 2)).card = 2 ^ n := by simp
  ext m; simp only [mem_forcingSpectrum_iff, ZMod.card, Finset.mem_Icc]
  constructor
  · rintro ⟨hm_le, hF⟩
    obtain ⟨S, -, hScard⟩ := Finset.exists_subset_card_eq (hm_le.trans_eq huniv.symm)
    obtain ⟨H, hH, hHcard⟩ := isForcing_iff.mp hF S hScard
    have hm4 : 4 ≤ m := by have := Finset.card_le_card (flatInter_subset S H); omega
    have hcompl := card_flatInter_add_compl S hH; rw [ZMod.card, hHcard] at hcompl
    have h4c : 4 ≤ Sᶜ.card := by have := Finset.card_le_card (flatInter_subset Sᶜ H); omega
    have hSc : Sᶜ.card = 2 ^ n - m := by simp [Finset.card_compl, hScard]
    omega
  · rintro ⟨hm4, hm_le⟩; exact ⟨by omega, isForcing_three_four_all hn hm4 hm_le⟩

/-! ### General-Position Counterexample for $k$-Flats with $k \ge 4$ -/

private def gpPoints (n : ℕ) : Option (Fin n) → (Fin n → ZMod 2)
  | none => 0
  | some i => Pi.single i 1

private theorem affineIndependent_gpPoints (n : ℕ) :
    AffineIndependent (ZMod 2) (gpPoints n) := by
  rw [affineIndependent_iff_linearIndependent_vsub (ZMod 2) (gpPoints n) none]
  have hbasis : LinearIndependent (ZMod 2) (fun i : Fin n ↦ Pi.single i (1 : ZMod 2)) := by
    convert (Pi.basisFun (ZMod 2) (Fin n)).linearIndependent using 1
    funext i; exact (Pi.basisFun_apply (ZMod 2) (Fin n) i).symm
  let e : { x : Option (Fin n) // x ≠ none } → Fin n := fun x ↦ match x with
    | ⟨none, hx⟩ => absurd rfl hx
    | ⟨some i, _⟩ => i
  have he_inj : Function.Injective e := by
    rintro ⟨(_ | i), hi⟩ ⟨(_ | j), hj⟩ h
    · exact absurd rfl hi
    · exact absurd rfl hi
    · exact absurd rfl hj
    · simp only [e] at h; subst h; rfl
  have hcomp : (fun x : { x : Option (Fin n) // x ≠ none } ↦ gpPoints n x -ᵥ gpPoints n none) =
      (fun i : Fin n ↦ Pi.single i (1 : ZMod 2)) ∘ e := by
    ext ⟨(_ | i), hi⟩ j <;> [exact absurd rfl hi; simp [gpPoints, e]]
  rw [hcomp]; exact hbasis.comp e he_inj

/-- For any $C \le n + 1$, $\mathbb{F}_2^n$ contains a $C$-element set in general position that
intersects every $k$-flat in at most $k + 1$ points (i.e., is $(k, k + 1)$-subspace evasive for
every $k$). -/
theorem exists_general_position_finset {n C : ℕ} (hC : C ≤ n + 1) :
    ∃ S : Finset (Fin n → ZMod 2),
      S.card = C ∧ ∀ k : ℕ, IsSubspaceEvasive (ZMod 2) k (k + 1) S := by
  classical
  have hp := affineIndependent_gpPoints n
  let P : Finset (Fin n → ZMod 2) := Finset.univ.image (gpPoints n)
  have hPcard : P.card = n + 1 := by
    rw [Finset.card_image_of_injective _ hp.injective, Finset.card_univ, Fintype.card_option,
      Fintype.card_fin]
  obtain ⟨S, hSP, hScard⟩ := Finset.exists_subset_card_eq (hC.trans_eq hPcard.symm)
  refine ⟨S, hScard, fun k ↦ isSubspaceEvasive_iff.mpr fun H hH ↦ ?_⟩
  let B := flatInter S H
  by_cases hB : B = ∅
  · change (B.card : ℝ) ≤ _; rw [hB, Finset.card_empty, Nat.cast_zero]; positivity
  · obtain ⟨b₀, hb₀⟩ := Finset.nonempty_iff_ne_empty.mpr hB
    have hB_sub_P : ∀ x ∈ B, x ∈ Set.range (gpPoints n) := fun x hx ↦ by
      simpa [P] using hSP (flatInter_subset S H hx)
    choose idx hidx using hB_sub_P
    have hB_indep : AffineIndependent (ZMod 2) (Subtype.val : B → (Fin n → ZMod 2)) := by
      have hidx_inj : Function.Injective (fun x : B ↦ idx x.1 x.2) := fun x y h ↦ Subtype.ext (by
        dsimp only at h; rw [← hidx x.1 x.2, h, hidx y.1 y.2])
      have hcomp : (Subtype.val : B → (Fin n → ZMod 2)) =
          gpPoints n ∘ (fun x : B ↦ idx x.1 x.2) := funext fun x ↦ (hidx x.1 x.2).symm
      rw [hcomp]; exact hp.comp_embedding ⟨_, hidx_inj⟩
    rw [affineIndependent_iff_linearIndependent_vsub (ZMod 2) _ ⟨b₀, hb₀⟩] at hB_indep
    let g : { x : B // x ≠ ⟨b₀, hb₀⟩ } → H.direction :=
      fun x ↦ ⟨x.1.1 - b₀,
        AffineSubspace.vsub_mem_direction (mem_flatInter.mp x.1.2).2 (mem_flatInter.mp hb₀).2⟩
    have hg_lin : LinearIndependent (ZMod 2) g := by
      have hmap : H.direction.subtype ∘ g =
          fun x : { x : B // x ≠ ⟨b₀, hb₀⟩ } ↦ (x.1 : Fin n → ZMod 2) -ᵥ b₀ := rfl
      exact LinearIndependent.of_comp H.direction.subtype (hmap ▸ hB_indep)
    have hle_fin := hg_lin.fintype_card_le_finrank
    rw [hH.finrank_direction] at hle_fin
    have hcard_eq : Fintype.card { x : B // x ≠ ⟨b₀, hb₀⟩ } + 1 = B.card := by
      rw [Fintype.card_subtype, Finset.filter_ne', Finset.card_erase_of_mem (Finset.mem_univ _),
        Finset.card_univ, Fintype.card_coe]
      have hpos : 0 < B.card := Finset.card_pos.mpr ⟨b₀, hb₀⟩
      omega
    exact_mod_cast (by omega : B.card ≤ k + 1)

/-- For $k \ge 4$ and $C \le n + 1$, $[n, C]_2 \not\to [k, 2^{k-1}]$. -/
theorem not_isForcing_half_flat_of_le {k C n : ℕ} (hk : 4 ≤ k) (hCn : C ≤ n + 1) :
    ¬ IsForcing (ZMod 2) n C k (2 ^ (k - 1)) := by
  obtain ⟨S, hScard, hEv⟩ := exists_general_position_finset hCn
  have hnat : k + 1 < 2 ^ (k - 1) := by
    induction k, hk using Nat.le_induction with
    | base => decide
    | succ m hm ih =>
      have hpow : 2 ^ (m + 1 - 1) = 2 * 2 ^ (m - 1) :=
        calc 2 ^ (m + 1 - 1) = 2 ^ ((m - 1) + 1) := by congr 1; omega
          _ = 2 * 2 ^ (m - 1) := by rw [pow_succ, mul_comm]
      omega
  have hlt : (k : ℝ) + 1 < ((2 ^ (k - 1) : ℕ) : ℝ) := by exact_mod_cast hnat
  rw [← hScard]; exact not_isForcing_of_isSubspaceEvasive hlt (hEv k)

/-- For every $k \ge 4$ and every integer $C$, there exists $n \ge k$ such that
$[n, C]_2 \not\to [k, 2^{k-1}]$. -/
theorem not_exists_const_forcing_half_flat {k : ℕ} (hk : 4 ≤ k) (C : ℕ) :
    ∃ n : ℕ, k ≤ n ∧ ¬ IsForcing (ZMod 2) n C k (2 ^ (k - 1)) :=
  ⟨max (C - 1) (k + 1), by omega, not_isForcing_half_flat_of_le hk (by omega)⟩

/-- For $k \ge 4$, no dimension-independent constant $C$ forces $[n, C]_2 \to [k, 2^{k-1}]$ for
all $n \ge k$. -/
theorem not_forall_isForcing_half_flat_of_four_le {k : ℕ} (hk : 4 ≤ k) :
    ¬ ∃ C : ℕ, ∀ n : ℕ, k ≤ n → IsForcing (ZMod 2) n C k (2 ^ (k - 1)) := by
  rintro ⟨C, hC⟩
  let ⟨n, hn, hnot⟩ := not_exists_const_forcing_half_flat hk C; exact hnot (hC n hn)

end Papers.arxiv_2305_05632
