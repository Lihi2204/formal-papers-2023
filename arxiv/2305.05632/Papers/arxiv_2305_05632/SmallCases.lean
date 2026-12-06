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

public import PaperLib.Combinatorics.Additive.Sidon
public import Papers.arxiv_2305_05632.Defs
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.LinearAlgebra.AffineSpace.Independent
import Mathlib.LinearAlgebra.Dimension.Free

/-!
# Forcing Spectra for Small Flat Dimensions and Sidon Sets in $\mathrm{AG}(n, 2)$

This module establishes the complete forcing spectra $\mathrm{Sp}(n; k, t)$ for $k = 1$ and
$k = 2$ (with $t \ne 4$), relates $[2, 4]$-free subsets of $\mathbb{F}_2^n$ to characteristic-$2$
Sidon sets and constructs the Bose--Ray-Chaudhuri set, determines $\mathrm{Sp}(n; 3, 4) =
[4, 2^n - 4]$ for all $n \ge 3$, and proves that no dimension-independent threshold forces
half-full $k$-flats for $k \ge 4$.

All proofs rely solely on standard Lean axioms.
-/

public section

namespace Papers.arxiv_2305_05632

/-! ### Characteristic-$2$ Linear and Affine Helpers -/

private theorem zmod2_cases (c : ZMod 2) : c = 0 ∨ c = 1 :=
  match c with
  | 0 => .inl rfl
  | 1 => .inr rfl

private theorem char2_add_self {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] (x : V) :
    x + x = 0 := by
  calc x + x = (1 : ZMod 2) • x + (1 : ZMod 2) • x := by simp
    _ = ((1 : ZMod 2) + 1) • x := (add_smul 1 1 x).symm
    _ = (0 : ZMod 2) • x := by rw [show (1 : ZMod 2) + 1 = 0 by decide]
    _ = 0 := zero_smul _ x

private theorem char2_neg_eq {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] (x : V) :
    -x = x :=
  (eq_neg_iff_add_eq_zero.mpr (char2_add_self x)).symm

private theorem char2_sub_eq_add {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] (x y : V) :
    x - y = x + y := by
  rw [sub_eq_add_neg, char2_neg_eq]

private theorem char2_add_eq_zero_iff {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    {x y : V} : x + y = 0 ↔ x = y := by
  rw [← char2_sub_eq_add, sub_eq_zero]

private theorem mem_span_singleton_zmod2 {n : ℕ} {v y : Fin n → ZMod 2} :
    y ∈ Submodule.span (ZMod 2) ({v} : Set (Fin n → ZMod 2)) ↔ y = 0 ∨ y = v := by
  rw [Submodule.mem_span_singleton]
  constructor
  · rintro ⟨c, rfl⟩
    rcases zmod2_cases c with rfl | rfl
    · exact .inl (zero_smul _ _)
    · exact .inr (one_smul _ _)
  · rintro (rfl | rfl)
    · exact ⟨0, zero_smul _ _⟩
    · exact ⟨1, one_smul _ _⟩

private theorem mem_cosetFlat_span_singleton {n : ℕ} {v x y : Fin n → ZMod 2} :
    y ∈ cosetFlat (Submodule.span (ZMod 2) ({v} : Set (Fin n → ZMod 2))) x ↔
      y = x ∨ y = x + v := by
  rw [mem_cosetFlat_iff, mem_span_singleton_zmod2, char2_sub_eq_add]
  constructor
  · rintro (h | h)
    · exact .inl (char2_add_eq_zero_iff.mp h)
    · right
      calc y = (x + x) + y := by rw [char2_add_self, zero_add]
        _ = x + (y + x) := by abel
        _ = x + v := by rw [h]
  · rintro (rfl | rfl)
    · exact .inl (char2_add_self y)
    · right
      calc (x + v) + x = (x + x) + v := by abel
        _ = v := by rw [char2_add_self, zero_add]

private theorem linearIndependent_pair_zmod2 {n : ℕ} {a b : Fin n → ZMod 2}
    (ha : a ≠ 0) (hb : b ≠ 0) (hab : a ≠ b) :
    LinearIndependent (ZMod 2) ![a, b] := by
  rw [Fintype.linearIndependent_iff]
  intro g hg i
  rw [Fin.sum_univ_two] at hg
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hg
  rcases zmod2_cases (g 0) with h0 | h0 <;> rcases zmod2_cases (g 1) with h1 | h1
  · fin_cases i <;> assumption
  · rw [h0, h1, zero_smul, one_smul, zero_add] at hg
    exact absurd hg hb
  · rw [h0, h1, one_smul, zero_smul, add_zero] at hg
    exact absurd hg ha
  · rw [h0, h1, one_smul, one_smul] at hg
    exact absurd (char2_add_eq_zero_iff.mp hg) hab

private theorem finrank_span_pair_zmod2 {n : ℕ} {a b : Fin n → ZMod 2}
    (ha : a ≠ 0) (hb : b ≠ 0) (hab : a ≠ b) :
    Module.finrank (ZMod 2) (Submodule.span (ZMod 2) ({a, b} : Set (Fin n → ZMod 2))) = 2 := by
  have hrange : Set.range ![a, b] = ({a, b} : Set (Fin n → ZMod 2)) := by
    ext z
    simp [or_comm]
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
  constructor
  · rintro (h | h | h | h)
    · exact .inl (char2_add_eq_zero_iff.mp h)
    · right; left
      calc y = (x + x) + y := by rw [char2_add_self, zero_add]
        _ = x + (y + x) := by abel
        _ = x + a := by rw [h]
    · right; right; left
      calc y = (x + x) + y := by rw [char2_add_self, zero_add]
        _ = x + (y + x) := by abel
        _ = x + b := by rw [h]
    · right; right; right
      calc y = (x + x) + y := by rw [char2_add_self, zero_add]
        _ = x + (y + x) := by abel
        _ = x + a + b := by rw [h]; abel
  · rintro (rfl | rfl | rfl | rfl)
    · exact .inl (char2_add_self y)
    · right; left
      calc (x + a) + x = (x + x) + a := by abel
        _ = a := by rw [char2_add_self, zero_add]
    · right; right; left
      calc (x + b) + x = (x + x) + b := by abel
        _ = b := by rw [char2_add_self, zero_add]
    · right; right; right
      calc (x + a + b) + x = (x + x) + (a + b) := by abel
        _ = a + b := by rw [char2_add_self, zero_add]

private theorem exists_basis_of_finrank_two {n : ℕ}
    {W : Submodule (ZMod 2) (Fin n → ZMod 2)} (hW : Module.finrank (ZMod 2) W = 2) :
    ∃ a b : Fin n → ZMod 2, a ≠ 0 ∧ b ≠ 0 ∧ a ≠ b ∧
      W = Submodule.span (ZMod 2) ({a, b} : Set (Fin n → ZMod 2)) := by
  let B := Module.finBasisOfFinrankEq (ZMod 2) W hW
  let a : Fin n → ZMod 2 := B 0
  let b : Fin n → ZMod 2 := B 1
  have ha0 : a ≠ 0 := fun h ↦ B.ne_zero 0 (Subtype.ext h)
  have hb0 : b ≠ 0 := fun h ↦ B.ne_zero 1 (Subtype.ext h)
  have hab : a ≠ b := fun h ↦ by
    have hinj := B.injective (Subtype.ext h)
    exact absurd hinj (by decide)
  refine ⟨a, b, ha0, hb0, hab, (Submodule.eq_of_le_of_finrank_eq ?_ ?_).symm⟩
  · rw [Submodule.span_le]
    rintro z (rfl | rfl)
    · exact (B 0).2
    · exact (B 1).2
  · rw [hW, finrank_span_pair_zmod2 ha0 hb0 hab]

private theorem flatInter_univ_cosetFlat_pair {n : ℕ} {a b : Fin n → ZMod 2}
    (x : Fin n → ZMod 2) :
    flatInter Finset.univ (cosetFlat (Submodule.span (ZMod 2) ({a, b} : Set _)) x) =
      {x, x + a, x + b, x + a + b} := by
  ext y
  rw [mem_flatInter, mem_cosetFlat_span_pair]
  simp

private theorem card_quad_zmod2 {n : ℕ} (x : Fin n → ZMod 2) {a b : Fin n → ZMod 2}
    (ha : a ≠ 0) (hb : b ≠ 0) (hab : a ≠ b) :
    ({x, x + a, x + b, x + a + b} : Finset (Fin n → ZMod 2)).card = 4 := by
  have h1 : x ∉ ({x + a, x + b, x + a + b} : Finset (Fin n → ZMod 2)) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    refine ⟨fun h ↦ ha (by simpa using congrArg (x + ·) h.symm),
      fun h ↦ hb (by simpa using congrArg (x + ·) h.symm), fun h ↦ ?_⟩
    have h0 : a + b = 0 := by
      calc a + b = (x + x) + (a + b) := by rw [char2_add_self, zero_add]
        _ = x + (x + a + b) := by abel
        _ = x + x := by rw [← h]
        _ = 0 := char2_add_self x
    exact hab (char2_add_eq_zero_iff.mp h0)
  have h2 : x + a ∉ ({x + b, x + a + b} : Finset (Fin n → ZMod 2)) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨fun h ↦ hab (add_left_cancel h), fun h ↦ hb (by
      have h' : (x + a) + 0 = (x + a) + b := by simpa [add_assoc] using h
      exact (add_left_cancel h').symm)⟩
  have h3 : x + b ≠ x + a + b := fun h ↦ ha (by
    have h' : (x + b) + 0 = (x + b) + a := by
      calc (x + b) + 0 = x + b := add_zero _
        _ = x + a + b := h
        _ = (x + b) + a := by abel
    exact (add_left_cancel h').symm)
  rw [Finset.card_insert_of_notMem h1, Finset.card_insert_of_notMem h2, Finset.card_pair h3]

/-! ### Forcing Spectra for $k = 1$ and $k = 2$ ($t \ne 4$) -/

/-- For $n \ge 1$, the spectrum of $2$-point intersections with $1$-flats in $\mathrm{AG}(n, 2)$
is $[2, 2^n]$. -/
theorem forcingSpectrum_one_two {n : ℕ} (hn : 1 ≤ n) :
    forcingSpectrum (ZMod 2) n 1 2 = Finset.Icc 2 (2 ^ n) := by
  have hpow : 2 ≤ 2 ^ n := by
    calc 2 = 2 ^ 1 := rfl
      _ ≤ 2 ^ n := Nat.pow_le_pow_right (by omega) hn
  ext m
  simp only [mem_forcingSpectrum_iff, ZMod.card, Finset.mem_Icc]
  constructor
  · rintro ⟨hm_le, hF⟩
    have huniv : (Finset.univ : Finset (Fin n → ZMod 2)).card = 2 ^ n := by simp
    obtain ⟨S, -, hScard⟩ := Finset.exists_subset_card_eq (hm_le.trans_eq huniv.symm)
    obtain ⟨H, -, hHcard⟩ := isForcing_iff.mp hF S hScard
    have hle := Finset.card_le_card (flatInter_subset S H)
    rw [hHcard, hScard] at hle
    exact ⟨hle, hm_le⟩
  · rintro ⟨hm2, hm_le⟩
    refine ⟨hm_le, isForcing_iff.mpr ?_⟩
    intro S hScard
    have h1lt : 1 < S.card := by omega
    obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp h1lt
    let v := x + y
    have hv : v ≠ 0 := fun h0 ↦ hxy (char2_add_eq_zero_iff.mp h0)
    let H := cosetFlat (Submodule.span (ZMod 2) ({v} : Set (Fin n → ZMod 2))) x
    refine ⟨H, isKFlat_cosetFlat_iff.mpr (finrank_span_singleton hv), ?_⟩
    have hinter : flatInter S H = {x, y} := by
      ext z
      rw [mem_flatInter, mem_cosetFlat_span_singleton, Finset.mem_insert, Finset.mem_singleton]
      have hxv : x + v = y := by
        dsimp [v]; rw [← add_assoc, char2_add_self, zero_add]
      rw [hxv]
      exact ⟨fun ⟨_, hz⟩ ↦ hz, fun hz ↦ ⟨by rcases hz with rfl | rfl <;> assumption, hz⟩⟩
    rw [hinter, Finset.card_pair hxy]

/-- For $n \ge 1$, the spectrum of $0$-point intersections with $1$-flats in $\mathrm{AG}(n, 2)$
is $[0, 2^n - 2]$. -/
theorem forcingSpectrum_one_zero {n : ℕ} (hn : 1 ≤ n) :
    forcingSpectrum (ZMod 2) n 1 0 = Finset.Icc 0 (2 ^ n - 2) := by
  have hpow : 2 ≤ 2 ^ n := by
    calc 2 = 2 ^ 1 := rfl
      _ ≤ 2 ^ n := Nat.pow_le_pow_right (by omega) hn
  rw [forcingSpectrum_compl_eq (by decide : 0 ≤ 2 ^ 1),
    show 2 ^ 1 - 0 = 2 by decide, forcingSpectrum_one_two hn]
  ext m
  simp only [Finset.mem_image, Finset.mem_Icc, zero_le, true_and]
  constructor
  · rintro ⟨k, ⟨hk2, hk_le⟩, rfl⟩
    omega
  · intro hm
    exact ⟨2 ^ n - m, ⟨by omega, by omega⟩, by omega⟩

/-- For $n \ge 1$, the spectrum of $1$-point intersections with $1$-flats in $\mathrm{AG}(n, 2)$
is $[1, 2^n - 1]$. -/
theorem forcingSpectrum_one_one {n : ℕ} (hn : 1 ≤ n) :
    forcingSpectrum (ZMod 2) n 1 1 = Finset.Icc 1 (2 ^ n - 1) := by
  have hpow : 2 ≤ 2 ^ n := by
    calc 2 = 2 ^ 1 := rfl
      _ ≤ 2 ^ n := Nat.pow_le_pow_right (by omega) hn
  ext m
  simp only [mem_forcingSpectrum_iff, ZMod.card, Finset.mem_Icc]
  have huniv : (Finset.univ : Finset (Fin n → ZMod 2)).card = 2 ^ n := by simp
  constructor
  · rintro ⟨hm_le, hF⟩
    obtain ⟨S, -, hScard⟩ := Finset.exists_subset_card_eq (hm_le.trans_eq huniv.symm)
    obtain ⟨H, hH, hHcard⟩ := isForcing_iff.mp hF S hScard
    have hle1 : 1 ≤ m := by
      have := Finset.card_le_card (flatInter_subset S H)
      omega
    have hcompl := card_flatInter_add_compl S hH
    rw [ZMod.card, pow_one, hHcard] at hcompl
    have hle2 : 1 ≤ Sᶜ.card := by
      have := Finset.card_le_card (flatInter_subset Sᶜ H)
      omega
    have hSc : Sᶜ.card = 2 ^ n - m := by simp [Finset.card_compl, hScard]
    omega
  · rintro ⟨hm1, hm_le⟩
    refine ⟨by omega, isForcing_iff.mpr ?_⟩
    intro S hScard
    have hS_ne : S.Nonempty := Finset.card_pos.mp (by omega)
    have hSc_card : Sᶜ.card = 2 ^ n - m := by simp [Finset.card_compl, hScard]
    have hSc_ne : Sᶜ.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨x, hx⟩ := hS_ne
    obtain ⟨y, hyc⟩ := hSc_ne
    have hy : y ∉ S := Finset.mem_compl.mp hyc
    have hxy : x ≠ y := fun h ↦ hy (h ▸ hx)
    let v := x + y
    have hv : v ≠ 0 := fun h0 ↦ hxy (char2_add_eq_zero_iff.mp h0)
    let H := cosetFlat (Submodule.span (ZMod 2) ({v} : Set (Fin n → ZMod 2))) x
    refine ⟨H, isKFlat_cosetFlat_iff.mpr (finrank_span_singleton hv), ?_⟩
    have hinter : flatInter S H = {x} := by
      ext z
      rw [mem_flatInter, mem_cosetFlat_span_singleton, Finset.mem_singleton]
      have hxv : x + v = y := by
        dsimp [v]; rw [← add_assoc, char2_add_self, zero_add]
      rw [hxv]
      exact ⟨fun ⟨hzS, hz⟩ ↦ hz.resolve_right (fun hzy ↦ hy (hzy ▸ hzS)),
        fun hzx ↦ ⟨hzx ▸ hx, .inl hzx⟩⟩
    rw [hinter, Finset.card_singleton]

/-- A subset $S \subseteq \mathbb{F}_2^n$ induces a $[2, 3]$-flat if and only if $S$ is not closed
under ternary sums $x + y + z$. -/
theorem exists_two_three_flat_iff {n : ℕ} (S : Finset (Fin n → ZMod 2)) :
    (∃ H : AffineSubspace (ZMod 2) (Fin n → ZMod 2),
      IsKFlat (ZMod 2) 2 H ∧ (flatInter S H).card = 3) ↔
      ∃ x ∈ S, ∃ y ∈ S, ∃ z ∈ S, x + y + z ∉ S := by
  constructor
  · rintro ⟨H, hH, hcard⟩
    have hunivH : (flatInter Finset.univ H).card = 4 := by
      simpa [ZMod.card] using card_flatInter_univ_of_isKFlat hH
    have hsub : flatInter S H ⊆ flatInter Finset.univ H := flatInter_mono (Finset.subset_univ S) H
    have hsdiff : (flatInter Finset.univ H \ flatInter S H).card = 1 := by
      rw [Finset.card_sdiff_of_subset hsub, hunivH, hcard]
    obtain ⟨w, hw_mem⟩ := Finset.card_pos.mp (hsdiff ▸ Nat.one_pos)
    rw [Finset.mem_sdiff, mem_flatInter, mem_flatInter] at hw_mem
    have hwH : w ∈ H := hw_mem.1.2
    have hwS : w ∉ S := fun h ↦ hw_mem.2 ⟨h, hwH⟩
    obtain ⟨a, b, ha0, hb0, hab, hdir⟩ := exists_basis_of_finrank_two hH.finrank_direction
    have hH_eq : H = cosetFlat (Submodule.span (ZMod 2) ({a, b} : Set _)) w := by
      rw [← hdir, cosetFlat_direction_eq hwH]
    have hfull : flatInter Finset.univ H = {w, w + a, w + b, w + a + b} := by
      rw [hH_eq, flatInter_univ_cosetFlat_pair]
    have hw_not_triple : w ∉ ({w + a, w + b, w + a + b} : Finset (Fin n → ZMod 2)) := by
      have h4 := card_quad_zmod2 w ha0 hb0 hab
      by_contra hmem
      rw [Finset.insert_eq_of_mem hmem] at h4
      have hle : ({w + a, w + b, w + a + b} : Finset (Fin n → ZMod 2)).card ≤ 3 :=
        (Finset.card_insert_le _ _).trans (Nat.succ_le_succ Finset.card_le_two)
      omega
    have hsub3 : flatInter S H ⊆ {w + a, w + b, w + a + b} := by
      intro u hu
      have hu4 : u ∈ ({w, w + a, w + b, w + a + b} : Finset _) := hfull ▸ hsub hu
      rw [Finset.mem_insert] at hu4
      exact hu4.resolve_left (fun huw ↦ hwS (huw ▸ (mem_flatInter.mp hu).1))
    have hcard3 : ({w + a, w + b, w + a + b} : Finset (Fin n → ZMod 2)).card = 3 := by
      have h4 := card_quad_zmod2 w ha0 hb0 hab
      rw [Finset.card_insert_of_notMem hw_not_triple] at h4
      exact Nat.succ.inj h4
    have heq3 : flatInter S H = {w + a, w + b, w + a + b} :=
      Finset.eq_of_subset_of_card_le hsub3 (by rw [hcard, hcard3])
    have hmem_of : ∀ u ∈ ({w + a, w + b, w + a + b} : Finset _), u ∈ S := fun u hu ↦ by
      rw [← heq3, mem_flatInter] at hu
      exact hu.1
    refine ⟨w + a, hmem_of _ (by simp), w + b, hmem_of _ (by simp),
      w + a + b, hmem_of _ (by simp), ?_⟩
    have hsum : (w + a) + (w + b) + (w + a + b) = w := by
      calc (w + a) + (w + b) + (w + a + b) = w + (w + w) + (a + a) + (b + b) := by abel
        _ = w := by rw [char2_add_self, char2_add_self, char2_add_self]; simp
    rwa [hsum]
  · rintro ⟨x, hx, y, hy, z, hz, hxyz⟩
    let a := x + y
    let b := x + z
    have ha0 : a ≠ 0 := fun h0 ↦ by
      have hyx : y = x := (char2_add_eq_zero_iff.mp h0).symm
      rw [hyx, char2_add_self, zero_add] at hxyz
      exact hxyz hz
    have hb0 : b ≠ 0 := fun h0 ↦ by
      have hzx : z = x := (char2_add_eq_zero_iff.mp h0).symm
      have heq : x + y + z = y := by
        rw [hzx]
        calc x + y + x = (x + x) + y := by abel
          _ = y := by rw [char2_add_self, zero_add]
      rw [heq] at hxyz
      exact hxyz hy
    have hab : a ≠ b := fun heq ↦ by
      have hyz : z = y := (add_left_cancel heq).symm
      rw [hyz, add_assoc, char2_add_self, add_zero] at hxyz
      exact hxyz hx
    let H := cosetFlat (Submodule.span (ZMod 2) ({a, b} : Set _)) x
    have hH : IsKFlat (ZMod 2) 2 H :=
      isKFlat_cosetFlat_iff.mpr (finrank_span_pair_zmod2 ha0 hb0 hab)
    refine ⟨H, hH, ?_⟩
    have hxa : x + a = y := by dsimp [a]; rw [← add_assoc, char2_add_self, zero_add]
    have hxb : x + b = z := by dsimp [b]; rw [← add_assoc, char2_add_self, zero_add]
    have hxab : x + a + b = x + y + z := by
      dsimp [a, b]
      calc x + (x + y) + (x + z) = (x + x) + (x + y + z) := by abel
        _ = x + y + z := by rw [char2_add_self, zero_add]
    have hinter : flatInter S H = {x, x + a, x + b} := by
      ext u
      rw [mem_flatInter, mem_cosetFlat_span_pair]
      simp only [Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨huS, rfl | rfl | rfl | rfl⟩
        · exact .inl rfl
        · exact .inr (.inl rfl)
        · exact .inr (.inr rfl)
        · rw [hxab] at huS; exact absurd huS hxyz
      · rintro (rfl | rfl | rfl)
        · exact ⟨hx, .inl rfl⟩
        · rw [hxa]; exact ⟨hy, .inr (.inl rfl)⟩
        · rw [hxb]; exact ⟨hz, .inr (.inr (.inl rfl))⟩
    have hnot_mem : x + a + b ∉ ({x, x + a, x + b} : Finset _) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      rw [hxab, hxa, hxb]
      refine ⟨fun h ↦ hxyz ?_, fun h ↦ hxyz ?_, fun h ↦ hxyz ?_⟩
      · rwa [h]
      · rwa [h]
      · rwa [h]
    have h4 := card_quad_zmod2 x ha0 hb0 hab
    have hpair_ins : ({x, x + a, x + b, x + a + b} : Finset _) =
        insert (x + a + b) {x, x + a, x + b} := by
      ext u; simp; tauto
    rw [hpair_ins, Finset.card_insert_of_notMem hnot_mem] at h4
    rw [hinter]
    omega

/-- A nonempty subset $S \subseteq \mathbb{F}_2^n$ is closed under ternary sums $x + y + z$ if and
only if $S$ is the point set of a $d$-flat in $\mathbb{F}_2^n$ for some $d \le n$. -/
theorem forall_add_three_mem_iff_exists_kFlat {n : ℕ}
    {S : Finset (Fin n → ZMod 2)} (hS : S.Nonempty) :
    (∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, x + y + z ∈ S) ↔
      ∃ (d : ℕ) (A : AffineSubspace (ZMod 2) (Fin n → ZMod 2)),
        d ≤ n ∧ IsKFlat (ZMod 2) d A ∧ S = flatInter Finset.univ A := by
  constructor
  · intro hclosed
    obtain ⟨x₀, hx₀⟩ := hS
    let W : Submodule (ZMod 2) (Fin n → ZMod 2) :=
      { carrier := {v | x₀ + v ∈ S}
        zero_mem' := by simpa using hx₀
        add_mem' := fun {u v} hu hv ↦ by
          have h3 := hclosed x₀ hx₀ (x₀ + u) hu (x₀ + v) hv
          have heq : x₀ + (x₀ + u) + (x₀ + v) = x₀ + (u + v) := by
            calc x₀ + (x₀ + u) + (x₀ + v) = (x₀ + x₀) + (x₀ + (u + v)) := by abel
              _ = x₀ + (u + v) := by rw [char2_add_self, zero_add]
          rwa [heq] at h3
        smul_mem' := fun c {u} hu ↦ by
          rcases zmod2_cases c with rfl | rfl
          · simpa using hx₀
          · simpa using hu }
    let A := cosetFlat W x₀
    have hA : IsKFlat (ZMod 2) (Module.finrank (ZMod 2) W) A := isKFlat_cosetFlat_iff.mpr rfl
    refine ⟨Module.finrank (ZMod 2) W, A, hA.finrank_le, hA, ?_⟩
    ext u
    simp only [A, mem_flatInter, Finset.mem_univ, true_and, mem_cosetFlat_iff,
      char2_sub_eq_add]
    change u ∈ S ↔ x₀ + (u + x₀) ∈ S
    have heq : x₀ + (u + x₀) = u := by
      calc x₀ + (u + x₀) = (x₀ + x₀) + u := by abel
        _ = u := by rw [char2_add_self, zero_add]
    rw [heq]
  · rintro ⟨d, A, _, hA, rfl⟩ x hx y hy z hz
    obtain ⟨W, x₀, _, rfl⟩ := hA.exists_eq_cosetFlat
    rw [mem_flatInter] at hx hy hz ⊢
    refine ⟨Finset.mem_univ _, ?_⟩
    rw [mem_cosetFlat_iff, char2_sub_eq_add] at hx hy hz ⊢
    have hmem := W.add_mem (W.add_mem hx.2 hy.2) hz.2
    have heq : (x + x₀) + (y + x₀) + (z + x₀) = x + y + z + x₀ := by
      calc (x + x₀) + (y + x₀) + (z + x₀) = x + y + z + (x₀ + x₀) + x₀ := by abel
        _ = x + y + z + x₀ := by rw [char2_add_self, add_zero]
    rwa [heq] at hmem

/-- For $n \ge 2$, the spectrum of $3$-point intersections with $2$-flats in $\mathrm{AG}(n, 2)$
is $[0, 2^n] \setminus (\{0\} \cup \{2^d : 0 \le d \le n\})$. -/
theorem forcingSpectrum_two_three {n : ℕ} (hn : 2 ≤ n) :
    forcingSpectrum (ZMod 2) n 2 3 =
      Finset.Icc 0 (2 ^ n) \ (insert 0 ((Finset.Icc 0 n).image (fun d ↦ 2 ^ d))) := by
  have hpow : 4 ≤ 2 ^ n := by
    calc 4 = 2 ^ 2 := rfl
      _ ≤ 2 ^ n := Nat.pow_le_pow_right (by omega) hn
  ext m
  simp only [mem_forcingSpectrum_iff, ZMod.card, Finset.mem_sdiff, Finset.mem_Icc, zero_le,
    true_and, Finset.mem_insert, Finset.mem_image, not_or, not_exists, not_and]
  constructor
  · rintro ⟨hm_le, hF⟩
    refine ⟨hm_le, ?_, ?_⟩
    · rintro rfl
      obtain ⟨H, -, hcard⟩ := isForcing_iff.mp hF ∅ rfl
      simp at hcard
    · intro d hd hm_eq
      obtain ⟨A, hA⟩ := exists_isKFlat_of_le (F := ZMod 2) hd
      let S := flatInter Finset.univ A
      have hScard : S.card = m := by
        rw [← hm_eq]
        simpa [S, ZMod.card] using card_flatInter_univ_of_isKFlat hA
      obtain ⟨H, hH, hHcard⟩ := isForcing_iff.mp hF S hScard
      have hex : ∃ x ∈ S, ∃ y ∈ S, ∃ z ∈ S, x + y + z ∉ S :=
        (exists_two_three_flat_iff S).mp ⟨H, hH, hHcard⟩
      have hS_ne : S.Nonempty := Finset.card_pos.mp (by rw [hScard, ← hm_eq]; positivity)
      have hall := (forall_add_three_mem_iff_exists_kFlat hS_ne).mpr ⟨d, A, hd, hA, rfl⟩
      obtain ⟨x, hx, y, hy, z, hz, hnot⟩ := hex
      exact hnot (hall x hx y hy z hz)
  · rintro ⟨hm_le, hm0, hnotpow⟩
    refine ⟨hm_le, isForcing_iff.mpr ?_⟩
    intro S hScard
    rw [exists_two_three_flat_iff]
    by_contra hno
    push Not at hno
    have hS_ne : S.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨d, A, hd, hA, hSeq⟩ := (forall_add_three_mem_iff_exists_kFlat hS_ne).mp hno
    have hcardA : S.card = 2 ^ d := by
      rw [hSeq]
      simpa [ZMod.card] using card_flatInter_univ_of_isKFlat hA
    exact hnotpow d hd (hScard.symm.trans hcardA).symm

/-- For $n \ge 2$, the spectrum of $1$-point intersections with $2$-flats in $\mathrm{AG}(n, 2)$
is $[0, 2^n] \setminus (\{2^n\} \cup \{2^n - 2^d : 0 \le d \le n\})$. -/
theorem forcingSpectrum_two_one {n : ℕ} (hn : 2 ≤ n) :
    forcingSpectrum (ZMod 2) n 2 1 =
      Finset.Icc 0 (2 ^ n) \
        (insert (2 ^ n) ((Finset.Icc 0 n).image (fun d ↦ 2 ^ n - 2 ^ d))) := by
  rw [forcingSpectrum_compl_eq (by decide : 1 ≤ 2 ^ 2),
    show 2 ^ 2 - 1 = 3 by decide, forcingSpectrum_two_three hn]
  ext m
  simp only [Finset.mem_image, Finset.mem_sdiff, Finset.mem_Icc, zero_le, true_and,
    Finset.mem_insert, not_or, not_exists, not_and]
  constructor
  · rintro ⟨k, ⟨hk_le, hk0, hkpow⟩, rfl⟩
    refine ⟨Nat.sub_le _ _, by omega, fun d hd heq ↦ ?_⟩
    have hd_pow : 2 ^ d ≤ 2 ^ n := Nat.pow_le_pow_right (by omega) hd
    exact hkpow d hd (by omega)
  · rintro ⟨hm_le, hmn, hmpow⟩
    refine ⟨2 ^ n - m, ⟨Nat.sub_le _ _, by omega, fun d hd heq ↦ ?_⟩, Nat.sub_sub_self hm_le⟩
    exact hmpow d hd (by omega)

private theorem exists_isKFlat_succ_join_parallel {n d : ℕ}
    {W : Submodule (ZMod 2) (Fin n → ZMod 2)} (hW : Module.finrank (ZMod 2) W = d)
    (S : Finset (Fin n → ZMod 2))
    {A₁ A₂ : AffineSubspace (ZMod 2) (Fin n → ZMod 2)}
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
    rw [eq_bot_iff]
    intro z hz
    have hzL : z = 0 ∨ z = v := mem_span_singleton_zmod2.mp hz.2
    exact (Submodule.mem_bot (ZMod 2)).mpr (hzL.resolve_right (fun hzv ↦ hvW (hzv ▸ hz.1)))
  have hdim : Module.finrank (ZMod 2) ↥(W ⊔ L) = d + 1 := by
    have hsup := Submodule.finrank_sup_add_finrank_inf_eq W L
    rw [hinf, finrank_bot, add_zero, hW, finrank_span_singleton hv0] at hsup
    exact hsup
  refine ⟨cosetFlat (W ⊔ L) x, isKFlat_cosetFlat_iff.mpr hdim, ?_⟩
  have hdisj : Disjoint (flatInter S A₁) (flatInter S A₂) := by
    rw [Finset.disjoint_left]
    intro z hz₁ hz₂
    have e₁ := hdir₁ ▸ cosetFlat_direction_eq (mem_flatInter.mp hz₁).2
    have e₂ := hdir₂ ▸ cosetFlat_direction_eq (mem_flatInter.mp hz₂).2
    exact hne₁₂ (e₁.symm.trans e₂)
  have hunion : flatInter S (cosetFlat (W ⊔ L) x) = flatInter S A₁ ∪ flatInter S A₂ := by
    ext z
    rw [Finset.mem_union, mem_flatInter, mem_flatInter, mem_flatInter, hA₁, hA₂,
      mem_cosetFlat_iff, mem_cosetFlat_iff, mem_cosetFlat_iff, Submodule.mem_sup]
    constructor
    · rintro ⟨hzS, w, hw, u, huL, hwuz⟩
      rcases mem_span_singleton_zmod2.mp huL with rfl | rfl
      · rw [add_zero] at hwuz
        exact .inl ⟨hzS, hwuz ▸ hw⟩
      · right
        refine ⟨hzS, ?_⟩
        have heq : z - y = w := by
          dsimp [v] at hwuz
          calc z - y = (z - x) - (y - x) := by abel
            _ = (w + (y - x)) - (y - x) := by rw [← hwuz]
            _ = w := by abel
        rwa [heq]
    · rintro (⟨hzS, hzx⟩ | ⟨hzS, hzy⟩)
      · exact ⟨hzS, z - x, hzx, 0, L.zero_mem, add_zero _⟩
      · refine ⟨hzS, z - y, hzy, v, Submodule.subset_span (Set.mem_singleton v), ?_⟩
        dsimp [v]; abel
  rw [hunion, Finset.card_union_of_disjoint hdisj]

/-- For $n \ge 2$, the spectrum of $2$-point intersections with $2$-flats in $\mathrm{AG}(n, 2)$
is $[2, 2^n - 2]$. -/
theorem forcingSpectrum_two_two {n : ℕ} (hn : 2 ≤ n) :
    forcingSpectrum (ZMod 2) n 2 2 = Finset.Icc 2 (2 ^ n - 2) := by
  have hpow : 4 ≤ 2 ^ n := by
    calc 4 = 2 ^ 2 := rfl
      _ ≤ 2 ^ n := Nat.pow_le_pow_right (by omega) hn
  have huniv : (Finset.univ : Finset (Fin n → ZMod 2)).card = 2 ^ n := by simp
  ext m
  simp only [mem_forcingSpectrum_iff, ZMod.card, Finset.mem_Icc]
  constructor
  · rintro ⟨hm_le, hF⟩
    obtain ⟨S, -, hScard⟩ := Finset.exists_subset_card_eq (hm_le.trans_eq huniv.symm)
    obtain ⟨H, hH, hHcard⟩ := isForcing_iff.mp hF S hScard
    have hle1 : 2 ≤ m := by
      have := Finset.card_le_card (flatInter_subset S H)
      omega
    have hcompl := card_flatInter_add_compl S hH
    rw [ZMod.card, hHcard] at hcompl
    have hle2 : 2 ≤ Sᶜ.card := by
      have := Finset.card_le_card (flatInter_subset Sᶜ H)
      omega
    have hSc : Sᶜ.card = 2 ^ n - m := by simp [Finset.card_compl, hScard]
    omega
  · rintro ⟨hm2, hm_le⟩
    refine ⟨by omega, isForcing_iff.mpr ?_⟩
    intro S hScard
    classical
    obtain ⟨s, hs⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
    have hSc_card : Sᶜ.card = 2 ^ n - m := by simp [Finset.card_compl, hScard]
    obtain ⟨s', hs'c⟩ := Finset.card_pos.mp (by omega : 0 < Sᶜ.card)
    have hs' : s' ∉ S := Finset.mem_compl.mp hs'c
    let v := s + s'
    have hv : v ≠ 0 := fun h0 ↦ hs' (char2_add_eq_zero_iff.mp h0 ▸ hs)
    let W₁ := Submodule.span (ZMod 2) ({v} : Set (Fin n → ZMod 2))
    have hW₁ : Module.finrank (ZMod 2) W₁ = 1 := finrank_span_singleton hv
    have hC₀_card : (flatInter S (cosetFlat W₁ s)).card = 1 := by
      have hinter : flatInter S (cosetFlat W₁ s) = {s} := by
        ext z
        rw [mem_flatInter, mem_cosetFlat_span_singleton, Finset.mem_singleton]
        have hsv : s + v = s' := by dsimp [v]; rw [← add_assoc, char2_add_self, zero_add]
        rw [hsv]
        exact ⟨fun ⟨hzS, hz⟩ ↦ hz.resolve_right (fun hzs' ↦ hs' (hzs' ▸ hzS)),
          fun hzs ↦ ⟨hzs ▸ hs, .inl hzs⟩⟩
      rw [hinter, Finset.card_singleton]
    by_cases hF₁ : 2 ≤ parallelFlatCount W₁ 1 S
    · rw [parallelFlatCount_def] at hF₁
      obtain ⟨A₁, hA₁, A₂, hA₂, hne⟩ := Finset.one_lt_card.mp hF₁
      rw [Finset.mem_filter] at hA₁ hA₂
      obtain ⟨H, hH, hcard⟩ :=
        exists_isKFlat_succ_join_parallel hW₁ S hA₁.2.1 hA₁.2.2.1 hA₂.2.1 hA₂.2.2.1 hne
      exact ⟨H, hH, by omega⟩
    · have hF₁_pos : 1 ≤ parallelFlatCount W₁ 1 S := by
        rw [parallelFlatCount_def]
        exact Finset.card_pos.mpr ⟨cosetFlat W₁ s, Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, cosetFlat_ne_bot W₁ s, cosetFlat_direction W₁ s, hC₀_card⟩⟩
      by_cases h02 : 1 ≤ parallelFlatCount W₁ 0 S ∧ 1 ≤ parallelFlatCount W₁ 2 S
      · obtain ⟨h0_pos, h2_pos⟩ := h02
        rw [parallelFlatCount_def] at h0_pos h2_pos
        obtain ⟨A₀, hA₀⟩ := Finset.card_pos.mp h0_pos
        obtain ⟨A₂, hA₂⟩ := Finset.card_pos.mp h2_pos
        rw [Finset.mem_filter] at hA₀ hA₂
        have hne : A₀ ≠ A₂ := fun heq ↦ by subst heq; omega
        obtain ⟨H, hH, hcard⟩ :=
          exists_isKFlat_succ_join_parallel hW₁ S hA₀.2.1 hA₀.2.2.1 hA₂.2.1 hA₂.2.2.1 hne
        exact ⟨H, hH, by omega⟩
      · have htot := sum_parallelFlatCount_total W₁ S
        have hw := sum_mul_parallelFlatCount_eq_card W₁ S
        rw [hW₁] at htot hw
        simp only [pow_one, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_mul,
          one_mul, zero_add] at htot hw
        have h2pow : 2 * 2 ^ (n - 1) = 2 ^ n := by
          conv_rhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ n), pow_succ, mul_comm]
        omega

/-! ### Characteristic-$2$ Sidon Sets and $[2, 4]$-Flats -/

/-- No subset of $\mathbb{F}_2^n$ of size at least $2$ satisfies the unguarded permutation-only
additive Sidon predicate `Set.IsAddSidon`, since distinct $a, c \in S$ satisfy $a + a = 0 = c + c$.
-/
theorem not_isAddSidon_of_card_ge_two {n : ℕ} {S : Finset (Fin n → ZMod 2)}
    (hS : 2 ≤ S.card) : ¬ Set.IsAddSidon (S : Set (Fin n → ZMod 2)) := by
  obtain ⟨a, ha, c, hc, hac⟩ := Finset.one_lt_card.mp hS
  intro hSid
  have h0 : a + a = c + c := by rw [char2_add_self, char2_add_self]
  rcases Set.isAddSidon_iff.mp hSid ha ha hc hc h0 with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> exact hac rfl

/-- Characteristic-$2$ Sidon property: sums of unordered pairs of distinct elements of $S$ are
pairwise distinct. -/
def IsBinarySidon {V : Type*} [AddCommGroup V] (S : Set V) : Prop :=
  ∀ ⦃a⦄, a ∈ S → ∀ ⦃b⦄, b ∈ S → ∀ ⦃c⦄, c ∈ S → ∀ ⦃d⦄, d ∈ S →
    a ≠ b → c ≠ d → a + b = c + d → ({a, b} : Set V) = {c, d}

/-- Definitional unfolding of `IsBinarySidon`. -/
theorem isBinarySidon_def {V : Type*} [AddCommGroup V] (S : Set V) :
    IsBinarySidon S = (∀ ⦃a⦄, a ∈ S → ∀ ⦃b⦄, b ∈ S → ∀ ⦃c⦄, c ∈ S → ∀ ⦃d⦄, d ∈ S →
      a ≠ b → c ≠ d → a + b = c + d → ({a, b} : Set V) = {c, d}) := by rfl

/-- Logical characterization of `IsBinarySidon`. -/
@[simp]
theorem isBinarySidon_iff {V : Type*} [AddCommGroup V] {S : Set V} :
    IsBinarySidon S ↔ ∀ ⦃a⦄, a ∈ S → ∀ ⦃b⦄, b ∈ S → ∀ ⦃c⦄, c ∈ S → ∀ ⦃d⦄, d ∈ S →
      a ≠ b → c ≠ d → a + b = c + d → ({a, b} : Set V) = {c, d} := by rfl

/-- A subset $S \subseteq \mathbb{F}_2^n$ induces a $[2, 4]$-flat if and only if $S$ is not a
characteristic-$2$ Sidon set. -/
theorem exists_two_four_flat_iff_not_isBinarySidon {n : ℕ}
    (S : Finset (Fin n → ZMod 2)) :
    (∃ H : AffineSubspace (ZMod 2) (Fin n → ZMod 2),
      IsKFlat (ZMod 2) 2 H ∧ (flatInter S H).card = 4) ↔
      ¬ IsBinarySidon (S : Set (Fin n → ZMod 2)) := by
  constructor
  · rintro ⟨H, hH, hcard⟩ hSid
    have hunivH : (flatInter Finset.univ H).card = 4 := by
      simpa [ZMod.card] using card_flatInter_univ_of_isKFlat hH
    have heqH : flatInter S H = flatInter Finset.univ H :=
      Finset.eq_of_subset_of_card_le (flatInter_mono (Finset.subset_univ S) H)
        (by rw [hunivH, hcard])
    obtain ⟨x, hxH⟩ := hH.nonempty
    obtain ⟨a, b, ha0, hb0, hab, hdir⟩ := exists_basis_of_finrank_two hH.finrank_direction
    have hH_eq : H = cosetFlat (Submodule.span (ZMod 2) ({a, b} : Set _)) x := by
      rw [← hdir, cosetFlat_direction_eq hxH]
    have hfull : flatInter S H = {x, x + a, x + b, x + a + b} := by
      rw [heqH, hH_eq, flatInter_univ_cosetFlat_pair]
    have hmem : ∀ u ∈ ({x, x + a, x + b, x + a + b} : Finset _), u ∈ S := fun u hu ↦ by
      rw [← hfull, mem_flatInter] at hu; exact hu.1
    have hne1 : x ≠ x + a := fun h ↦ ha0 (by simpa using congrArg (x + ·) h.symm)
    have hne2 : x + b ≠ x + a + b := fun h ↦ ha0 (by
      have h' : (x + b) + 0 = (x + b) + a := by
        calc (x + b) + 0 = x + b := add_zero _
          _ = x + a + b := h
          _ = (x + b) + a := by abel
      exact (add_left_cancel h').symm)
    have hsum : x + (x + a) = (x + b) + (x + a + b) := by
      calc x + (x + a) = (x + x) + a := by abel
        _ = a := by rw [char2_add_self, zero_add]
        _ = (x + x) + (b + b) + a := by rw [char2_add_self, char2_add_self]; simp
        _ = (x + b) + (x + a + b) := by abel
    have hpair := isBinarySidon_iff.mp hSid (hmem _ (by simp)) (hmem _ (by simp))
      (hmem _ (by simp)) (hmem _ (by simp)) hne1 hne2 hsum
    have hx_in : x ∈ ({x + b, x + a + b} : Set _) := hpair ▸ Set.mem_insert x _
    rcases Set.mem_insert_iff.mp hx_in with hxb | hxab
    · exact hb0 (by simpa using congrArg (x + ·) hxb.symm)
    · rw [Set.mem_singleton_iff] at hxab
      have h0 : a + b = 0 := by
        calc a + b = (x + x) + (a + b) := by rw [char2_add_self, zero_add]
          _ = x + (x + a + b) := by abel
          _ = x + x := by rw [← hxab]
          _ = 0 := char2_add_self x
      exact hab (char2_add_eq_zero_iff.mp h0)
  · intro hnot
    rw [isBinarySidon_iff] at hnot
    push Not at hnot
    obtain ⟨p₁, hp₁, p₂, hp₂, p₃, hp₃, p₄, hp₄, h12, h34, hsum, hneq⟩ := hnot
    have hp13 : p₁ ≠ p₃ := fun h ↦ hneq (by
      subst h; have h24 : p₂ = p₄ := add_left_cancel hsum; subst h24; rfl)
    have hp14 : p₁ ≠ p₄ := fun h ↦ hneq (by
      subst h
      have h23 : p₂ = p₃ := add_left_cancel (hsum.trans (add_comm p₃ p₁))
      subst h23; exact Set.pair_comm p₁ p₂)
    have hp23 : p₂ ≠ p₃ := fun h ↦ hp14 (by
      have heq : p₁ + p₂ = p₃ + p₄ := hsum
      rw [h, add_comm p₁ p₃] at heq
      exact add_left_cancel heq)
    let a := p₁ + p₂
    let b := p₁ + p₃
    have ha0 : a ≠ 0 := fun h0 ↦ h12 (char2_add_eq_zero_iff.mp h0)
    have hb0 : b ≠ 0 := fun h0 ↦ hp13 (char2_add_eq_zero_iff.mp h0)
    have hab : a ≠ b := fun heq ↦ hp23 (add_left_cancel heq)
    let H := cosetFlat (Submodule.span (ZMod 2) ({a, b} : Set _)) p₁
    refine ⟨H, isKFlat_cosetFlat_iff.mpr (finrank_span_pair_zmod2 ha0 hb0 hab), ?_⟩
    have hp1a : p₁ + a = p₂ := by dsimp [a]; rw [← add_assoc, char2_add_self, zero_add]
    have hp1b : p₁ + b = p₃ := by dsimp [b]; rw [← add_assoc, char2_add_self, zero_add]
    have hp1ab : p₁ + a + b = p₄ := by
      dsimp [a, b]
      calc p₁ + (p₁ + p₂) + (p₁ + p₃) = p₁ + (p₁ + p₂) + p₁ + p₃ := by abel
        _ = (p₁ + p₁) + (p₃ + p₃) + p₄ := by rw [hsum]; abel
        _ = p₄ := by rw [char2_add_self, char2_add_self]; simp
    have hinter : flatInter S H = {p₁, p₁ + a, p₁ + b, p₁ + a + b} := by
      ext u
      rw [mem_flatInter, mem_cosetFlat_span_pair]
      simp only [Finset.mem_insert, Finset.mem_singleton]
      exact ⟨fun ⟨_, hu⟩ ↦ hu, fun hu ↦ ⟨by
        rcases hu with rfl | rfl | rfl | rfl
        · exact hp₁
        · rwa [hp1a]
        · rwa [hp1b]
        · rwa [hp1ab], hu⟩⟩
    rw [hinter, card_quad_zmod2 p₁ ha0 hb0 hab]

private theorem choose_two_le_of_isBinarySidon {n : ℕ} {S : Finset (Fin n → ZMod 2)}
    (hSid : IsBinarySidon (S : Set (Fin n → ZMod 2))) :
    S.card.choose 2 ≤ 2 ^ n - 1 := by
  have hle : ∀ v ∈ Finset.univ.erase (0 : Fin n → ZMod 2), diffPairCount S v ≤ 1 := by
    intro v hv_mem
    have hv : v ≠ 0 := Finset.ne_of_mem_erase hv_mem
    by_contra hgt
    let F := S.filter (fun x ↦ x + v ∈ S)
    have h4 : 4 ≤ F.card := by
      have h2 := two_mul_diffPairCount_eq S hv
      change 2 * diffPairCount S v = F.card at h2
      omega
    obtain ⟨x, hxF⟩ := Finset.card_pos.mp (by omega : 0 < F.card)
    have hpair_le : ({x, x + v} : Finset (Fin n → ZMod 2)).card ≤ 2 := Finset.card_le_two
    have hsdiff_pos : 0 < (F \ {x, x + v}).card := by
      have hle_sdiff := Finset.le_card_sdiff {x, x + v} F; omega
    obtain ⟨y, hy_mem⟩ := Finset.card_pos.mp hsdiff_pos
    rw [Finset.mem_sdiff] at hy_mem
    obtain ⟨hyF, hy_not⟩ := hy_mem
    rw [Finset.mem_filter] at hxF hyF
    have hxv : x ≠ x + v := fun h ↦ hv (by simpa using congrArg (x + ·) h.symm)
    have hyv : y ≠ y + v := fun h ↦ hv (by simpa using congrArg (y + ·) h.symm)
    have hsum : x + (x + v) = y + (y + v) := by
      calc x + (x + v) = (x + x) + v := by abel
        _ = (y + y) + v := by rw [char2_add_self, char2_add_self]
        _ = y + (y + v) := by abel
    have heq := isBinarySidon_iff.mp hSid hxF.1 hxF.2 hyF.1 hyF.2 hxv hyv hsum
    have hy_in : y ∈ ({x, x + v} : Set _) := heq.symm ▸ Set.mem_insert y _
    exact hy_not (by simpa using hy_in)
  calc S.card.choose 2 = ∑ v ∈ Finset.univ.erase 0, diffPairCount S v :=
        (sum_diffPairCount_eq_choose S).symm
    _ ≤ ∑ _v ∈ Finset.univ.erase (0 : Fin n → ZMod 2), 1 := Finset.sum_le_sum hle
    _ = 2 ^ n - 1 := by simp

/-- Every subset of $\mathbb{F}_2^n$ ($n \ge 2$) of size at least $2 \cdot 2^{n / 2}$ induces a
$[2, 4]$-flat. -/
theorem sidon_prop_one :
    ∃ C : ℝ, 0 < C ∧ ∀ {n m : ℕ}, 2 ≤ n → C * (2 : ℝ) ^ ((n : ℝ) / 2) ≤ (m : ℝ) →
      IsForcing (ZMod 2) n m 2 4 := by
  refine ⟨2, by positivity, fun {n m} hn hm ↦ isForcing_iff.mpr fun S hScard ↦ ?_⟩
  rw [exists_two_four_flat_iff_not_isBinarySidon]
  intro hSid
  have hchoose := choose_two_le_of_isBinarySidon hSid
  rw [hScard] at hchoose
  have h2mul : m * (m - 1) ≤ 2 * (2 ^ n - 1) := by
    rw [Nat.choose_two_right] at hchoose
    rcases Nat.even_or_odd' m with ⟨k, rfl | rfl⟩
    · have : 2 * k * (2 * k - 1) = 2 * (k * (2 * k - 1)) := by ring
      omega
    · have : (2 * k + 1) * (2 * k + 1 - 1) = 2 * ((2 * k + 1) * k) := by simp; ring
      omega
  let x : ℝ := (2 : ℝ) ^ ((n : ℝ) / 2)
  have hx_ge : 2 ≤ x := by
    dsimp [x]
    calc (2 : ℝ) = (2 : ℝ) ^ (1 : ℝ) := (Real.rpow_one 2).symm
      _ ≤ (2 : ℝ) ^ ((n : ℝ) / 2) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by
          have : (2 : ℝ) ≤ n := by exact_mod_cast hn
          linarith)
  have hx_sq : x ^ 2 = (2 ^ n : ℝ) := by
    dsimp [x]
    rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (by positivity)]
    have hexp : (n : ℝ) / 2 * (2 : ℕ) = (n : ℝ) := by push_cast; ring
    rw [hexp, Real.rpow_natCast]
  have hm4 : 4 ≤ m := by
    have : (4 : ℝ) ≤ m := by linarith
    exact_mod_cast this
  have hpow1 : 1 ≤ 2 ^ n := Nat.one_le_two_pow
  have hreal_le : (m : ℝ) * ((m : ℝ) - 1) ≤ 2 * (x ^ 2 - 1) := by
    rw [hx_sq]
    have hcast : ((m * (m - 1) : ℕ) : ℝ) ≤ ((2 * (2 ^ n - 1) : ℕ) : ℝ) := by
      exact_mod_cast h2mul
    rw [Nat.cast_mul, Nat.cast_sub (by omega), Nat.cast_one] at hcast
    rw [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sub hpow1, Nat.cast_pow, Nat.cast_ofNat,
      Nat.cast_one] at hcast
    exact hcast
  nlinarith

private theorem pair_eq_of_add_and_cube_add_eq {K : Type*} [Field K] [Module (ZMod 2) K]
    {a b c d : K} (hab : a ≠ b) (h1 : a + b = c + d) (h3 : a ^ 3 + b ^ 3 = c ^ 3 + d ^ 3) :
    ({a, b} : Set K) = {c, d} := by
  have h2 : (2 : K) = 0 := by rw [← one_add_one_eq_two]; exact char2_add_self 1
  have hcube : ∀ x y : K, (x + y) ^ 3 + (x ^ 3 + y ^ 3) = x * y * (x + y) := fun x y ↦ by
    calc (x + y) ^ 3 + (x ^ 3 + y ^ 3)
        = 2 * (x ^ 3 + y ^ 3) + (2 + 1) * (x * y * (x + y)) := by ring
      _ = x * y * (x + y) := by rw [h2]; ring
  have hs0 : a + b ≠ 0 := fun h0 ↦ hab (char2_add_eq_zero_iff.mp h0)
  have hprod_mul : a * b * (a + b) = c * d * (a + b) := by
    rw [← hcube a b, h1, h3, hcube c d, ← h1]
  have hprod : a * b = c * d := mul_right_cancel₀ hs0 hprod_mul
  have hquad : (c - a) * (c - b) = 0 := by
    calc (c - a) * (c - b) = c ^ 2 - (a + b) * c + a * b := by ring
      _ = c ^ 2 - (c + d) * c + c * d := by rw [h1, hprod]
      _ = 0 := by ring
  rcases mul_eq_zero.mp hquad with hca | hcb
  · have hca' : c = a := sub_eq_zero.mp hca
    have hbd : b = d := by rw [hca'] at h1; exact add_left_cancel h1
    rw [hca', hbd]
  · have hcb' : c = b := sub_eq_zero.mp hcb
    have had : a = d := by rw [hcb'] at h1; exact add_left_cancel ((add_comm b a).trans h1)
    rw [hcb', had, Set.pair_comm]

private noncomputable def brcEquiv {n : ℕ} (hn : 2 ≤ n) (heven : Even n) :
    (GaloisField 2 (n / 2) × GaloisField 2 (n / 2)) ≃ₗ[ZMod 2] (Fin n → ZMod 2) :=
  LinearEquiv.ofFinrankEq _ _ (by
    have hr0 : n / 2 ≠ 0 := by omega
    have h2r : n / 2 + n / 2 = n := by obtain ⟨k, rfl⟩ := heven; omega
    rw [Module.finrank_prod, GaloisField.finrank 2 hr0, Module.finrank_fin_fun, h2r])

/-- The Bose--Ray-Chaudhuri Sidon set $\{(x, x^3) : x \in \mathbb{F}_{2^{n/2}}\}$ transported to
$\mathbb{F}_2^n$ for even $n \ge 2$. -/
noncomputable def boseRayChaudhuriSet {n : ℕ} (hn : 2 ≤ n) (heven : Even n) :
    Finset (Fin n → ZMod 2) := by
  classical
  let _ : Fintype (GaloisField 2 (n / 2)) := Fintype.ofFinite _
  exact (Finset.univ : Finset (GaloisField 2 (n / 2))).image
    (fun x ↦ brcEquiv hn heven (x, x ^ 3))

/-- The Bose--Ray-Chaudhuri set in $\mathbb{F}_2^n$ has cardinality $2^{n / 2}$. -/
theorem card_boseRayChaudhuriSet {n : ℕ} (hn : 2 ≤ n) (heven : Even n) :
    (boseRayChaudhuriSet hn heven).card = 2 ^ (n / 2) := by
  classical
  let _ : Fintype (GaloisField 2 (n / 2)) := Fintype.ofFinite _
  have hinj : Function.Injective (fun x : GaloisField 2 (n / 2) ↦ brcEquiv hn heven (x, x ^ 3)) :=
    fun x y hxy ↦ (Prod.mk.inj ((brcEquiv hn heven).injective hxy)).1
  have heq : boseRayChaudhuriSet hn heven =
      (Finset.univ : Finset (GaloisField 2 (n / 2))).image
        (fun x ↦ brcEquiv hn heven (x, x ^ 3)) := by
    unfold boseRayChaudhuriSet
    rfl
  have hconv : (Finset.univ : Finset (GaloisField 2 (n / 2))).card = 2 ^ (n / 2) := by
    rw [Finset.card_univ, Module.card_eq_pow_finrank (K := ZMod 2),
      GaloisField.finrank 2 (by omega), ZMod.card]
  rw [heq, Finset.card_image_of_injective _ hinj, hconv]

/-- The Bose--Ray-Chaudhuri set in $\mathbb{F}_2^n$ is a characteristic-$2$ Sidon set. -/
theorem isBinarySidon_boseRayChaudhuriSet {n : ℕ} (hn : 2 ≤ n) (heven : Even n) :
    IsBinarySidon ((boseRayChaudhuriSet hn heven : Finset (Fin n → ZMod 2)) :
      Set (Fin n → ZMod 2)) := by
  classical
  let _ : Fintype (GaloisField 2 (n / 2)) := Fintype.ofFinite _
  rw [isBinarySidon_iff]
  intro u hu v hv w hw z hz huv hwz hsum
  have hmem : ∀ y, y ∈ ((boseRayChaudhuriSet hn heven : Finset (Fin n → ZMod 2)) :
      Set (Fin n → ZMod 2)) ↔
      ∃ x : GaloisField 2 (n / 2), brcEquiv hn heven (x, x ^ 3) = y := by
    intro y
    unfold boseRayChaudhuriSet
    simp only [Finset.mem_coe, Finset.mem_image, Finset.mem_univ, true_and]
  rw [hmem] at hu hv hw hz
  obtain ⟨a, rfl⟩ := hu; obtain ⟨b, rfl⟩ := hv
  obtain ⟨c, rfl⟩ := hw; obtain ⟨d, rfl⟩ := hz
  let e := brcEquiv hn heven
  have hab : a ≠ b := fun h ↦ huv (by subst h; rfl)
  have hmap : (a + b, a ^ 3 + b ^ 3) = (c + d, c ^ 3 + d ^ 3) := by
    apply e.injective
    calc e (a + b, a ^ 3 + b ^ 3)
        = e ((a, a ^ 3) + (b, b ^ 3)) := rfl
      _ = e (a, a ^ 3) + e (b, b ^ 3) := e.map_add _ _
      _ = e (c, c ^ 3) + e (d, d ^ 3) := hsum
      _ = e ((c, c ^ 3) + (d, d ^ 3)) := (e.map_add _ _).symm
      _ = e (c + d, c ^ 3 + d ^ 3) := rfl
  obtain ⟨h1, h3⟩ := Prod.mk.inj hmap
  have hset := pair_eq_of_add_and_cube_add_eq hab h1 h3
  have himg := congrArg (Set.image (fun x : GaloisField 2 (n / 2) ↦ e (x, x ^ 3))) hset
  simpa [Set.image_pair] using himg

/-- For even $n \ge 2$, $[n, 2^{n / 2}]_2 \not\to [2, 4]$. -/
theorem sidon_prop_two {n : ℕ} (hn : 2 ≤ n) (heven : Even n) :
    ¬ IsForcing (ZMod 2) n (2 ^ (n / 2)) 2 4 := by
  rw [not_isForcing_iff]
  refine ⟨boseRayChaudhuriSet hn heven, card_boseRayChaudhuriSet hn heven, fun H hH hcard ↦ ?_⟩
  exact ((exists_two_four_flat_iff_not_isBinarySidon _).mp ⟨H, hH, hcard⟩)
    (isBinarySidon_boseRayChaudhuriSet hn heven)

end Papers.arxiv_2305_05632

