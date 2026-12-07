module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tom Meyerovitch, Shrey Sanadhya, Yaar
   Solomon, "Periodicity of joint co-tiles in $\mathbb{Z}^d$", arXiv:2301.11255v4,
   https://arxiv.org/abs/2301.11255 (Discrete Analysis 2024:13, DOI: 10.19086/da.125855).
   Original paper copyright (c) 2023 Tom Meyerovitch, Shrey Sanadhya, and Yaar Solomon,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by
   the original authors is implied. See README.md.
-/

public import Papers.arxiv_2301_11255.Defs
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.GroupTheory.OrderOfElement

import Mathlib.Data.Nat.Choose.Dvd
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Topology.Order.Bornology

/-!
# Dilation Lemma for Bounded Integer-Valued Co-Tiles

Formalizes the dilation lemma (Lemma 3.2) and its supporting arithmetic, torsion, integer-range,
and tile-dilation infrastructure from Section 3 of Tom Meyerovitch, Shrey Sanadhya, and Yaar
Solomon, *Periodicity of joint co-tiles in $\mathbb{Z}^d$* (`arXiv:2301.11255v4`, Discrete Analysis
2024:13).

## Main declarations

- `primeProdLe`, `primeProdLe_pos`, `dvd_primeProdLe_of_prime_le`,
  `primeProdLe_dvd_primeProdLe`, `lt_of_prime_coprime_primeProdLe`.
- `finite_range_of_isBounded_int`, `intRangeMin`, `intRangeMax`, `intRangeDiam`,
  `intRangeDiam_indicator_le`, `isBounded_range_indicator_int`, `isBounded_range_cast_real`.
- `torsionOrderProd`, `torsionOrderProd_pos`, `addOrderOf_dvd_torsionOrderProd`,
  `torsionOrderProd_eq_one_of_torsionFree`, `torsionOrderProd_dilateTile_dvd`.
- `dilateTile`, `injOn_nsmul_of_coprime_torsionOrderProd`,
  `card_dilateTile_eq_of_coprime_torsionOrderProd`, `finsetIndConv_dilateTile_eq_sum`,
  `dilateTile_torsionPart_eq`.
- `dilation_lemma_coprime`, `dilation_lemma`, `dilation_lemma_torsionFree`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2301.11255v4`):
- **Section 3**: Lemma 3.2 (`main.tex:644-654`) and Eq. (8) (`main.tex:661`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2301_11255

open Set Function

/-! ### 1. Primorial products `primeProdLe` -/

section PrimeProd

/-- The product of all prime numbers less than or equal to `B`. -/
def primeProdLe (B : ℕ) : ℕ :=
  ∏ p ∈ (Finset.range (B + 1)).filter Nat.Prime, p
theorem primeProdLe_def (B : ℕ) :
    primeProdLe B = ∏ p ∈ (Finset.range (B + 1)).filter Nat.Prime, p := by rfl

theorem primeProdLe_pos (B : ℕ) : 0 < primeProdLe B :=
  Finset.prod_pos fun _ hp ↦ (Finset.mem_filter.mp hp).2.pos

theorem primeProdLe_ne_zero (B : ℕ) : primeProdLe B ≠ 0 := (primeProdLe_pos B).ne'

theorem dvd_primeProdLe_of_prime_le {B p : ℕ} (hp : p.Prime) (hpB : p ≤ B) :
    p ∣ primeProdLe B :=
  Finset.dvd_prod_of_mem _
    (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hpB), hp⟩)

theorem primeProdLe_dvd_primeProdLe {B₁ B₂ : ℕ} (h : B₁ ≤ B₂) :
    primeProdLe B₁ ∣ primeProdLe B₂ :=
  Finset.prod_dvd_prod_of_subset _ _ _
    (Finset.filter_subset_filter _ (Finset.range_mono (Nat.succ_le_succ h)))

theorem lt_of_prime_coprime_primeProdLe {B p : ℕ} (hp : p.Prime)
    (hcop : Nat.Coprime p (primeProdLe B)) : B < p := by
  by_contra hle
  exact hp.not_dvd_one <| hcop.gcd_eq_one ▸
    Nat.dvd_gcd dvd_rfl (dvd_primeProdLe_of_prime_le hp (Nat.le_of_not_lt hle))

end PrimeProd

/-! ### 2. Bounded integer-valued functions: min, max, and range diameter -/

section IntRange

/-- The range of a bounded integer-valued function is finite. -/
theorem finite_range_of_isBounded_int {Γ : Type*} {f : Γ → ℤ}
    (hbdd : Bornology.IsBounded (Set.range f)) : (Set.range f).Finite := by
  obtain ⟨L, hL⟩ := hbdd.bddBelow; obtain ⟨U, hU⟩ := hbdd.bddAbove
  exact (Set.finite_Icc L U).subset fun _ hz ↦ ⟨hL hz, hU hz⟩

/-- The minimum value attained by a bounded function `f : Γ → ℤ` (or `0` if `Γ` is empty). -/
noncomputable def intRangeMin {Γ : Type*} (f : Γ → ℤ)
    (hbdd : Bornology.IsBounded (Set.range f)) : ℤ :=
  if h : (finite_range_of_isBounded_int hbdd).toFinset.Nonempty then
    (finite_range_of_isBounded_int hbdd).toFinset.min' h else 0
theorem intRangeMin_def {Γ : Type*} (f : Γ → ℤ) (hbdd : Bornology.IsBounded (Set.range f)) :
    intRangeMin f hbdd = if h : (finite_range_of_isBounded_int hbdd).toFinset.Nonempty then
      (finite_range_of_isBounded_int hbdd).toFinset.min' h else 0 := by rfl

/-- The maximum value attained by a bounded function `f : Γ → ℤ` (or `0` if `Γ` is empty). -/
noncomputable def intRangeMax {Γ : Type*} (f : Γ → ℤ)
    (hbdd : Bornology.IsBounded (Set.range f)) : ℤ :=
  if h : (finite_range_of_isBounded_int hbdd).toFinset.Nonempty then
    (finite_range_of_isBounded_int hbdd).toFinset.max' h else 0
theorem intRangeMax_def {Γ : Type*} (f : Γ → ℤ) (hbdd : Bornology.IsBounded (Set.range f)) :
    intRangeMax f hbdd = if h : (finite_range_of_isBounded_int hbdd).toFinset.Nonempty then
      (finite_range_of_isBounded_int hbdd).toFinset.max' h else 0 := by rfl

/-- The integer range diameter `max f - min f` of a bounded function `f : Γ → ℤ`. -/
noncomputable def intRangeDiam {Γ : Type*} (f : Γ → ℤ)
    (hbdd : Bornology.IsBounded (Set.range f)) : ℕ :=
  (intRangeMax f hbdd - intRangeMin f hbdd).toNat
theorem intRangeDiam_def {Γ : Type*} (f : Γ → ℤ) (hbdd : Bornology.IsBounded (Set.range f)) :
    intRangeDiam f hbdd = (intRangeMax f hbdd - intRangeMin f hbdd).toNat := by rfl

theorem intRangeMin_le {Γ : Type*} {f : Γ → ℤ} (hbdd : Bornology.IsBounded (Set.range f))
    (x : Γ) : intRangeMin f hbdd ≤ f x := by
  have hm := (Set.Finite.mem_toFinset (finite_range_of_isBounded_int hbdd)).mpr ⟨x, rfl⟩
  rw [intRangeMin_def, dite_eq_left ⟨f x, hm⟩]; exact Finset.min'_le _ _ hm

theorem le_intRangeMax {Γ : Type*} {f : Γ → ℤ} (hbdd : Bornology.IsBounded (Set.range f))
    (x : Γ) : f x ≤ intRangeMax f hbdd := by
  have hm := (Set.Finite.mem_toFinset (finite_range_of_isBounded_int hbdd)).mpr ⟨x, rfl⟩
  rw [intRangeMax_def, dite_eq_left ⟨f x, hm⟩]; exact Finset.le_max' _ _ hm

theorem intRangeMin_mem_range {Γ : Type*} [Nonempty Γ] {f : Γ → ℤ}
    (hbdd : Bornology.IsBounded (Set.range f)) : intRangeMin f hbdd ∈ Set.range f := by
  obtain ⟨x₀⟩ := ‹Nonempty Γ›
  have hne : (finite_range_of_isBounded_int hbdd).toFinset.Nonempty :=
    ⟨f x₀, (Set.Finite.mem_toFinset _).mpr ⟨x₀, rfl⟩⟩
  rw [intRangeMin_def, dite_eq_left hne]
  exact (Set.Finite.mem_toFinset _).mp (Finset.min'_mem _ hne)

theorem intRangeMax_mem_range {Γ : Type*} [Nonempty Γ] {f : Γ → ℤ}
    (hbdd : Bornology.IsBounded (Set.range f)) : intRangeMax f hbdd ∈ Set.range f := by
  obtain ⟨x₀⟩ := ‹Nonempty Γ›
  have hne : (finite_range_of_isBounded_int hbdd).toFinset.Nonempty :=
    ⟨f x₀, (Set.Finite.mem_toFinset _).mpr ⟨x₀, rfl⟩⟩
  rw [intRangeMax_def, dite_eq_left hne]
  exact (Set.Finite.mem_toFinset _).mp (Finset.max'_mem _ hne)

theorem intRangeMin_le_intRangeMax {Γ : Type*} (f : Γ → ℤ)
    (hbdd : Bornology.IsBounded (Set.range f)) : intRangeMin f hbdd ≤ intRangeMax f hbdd := by
  rw [intRangeMin_def, intRangeMax_def]
  split_ifs with h
  · exact Finset.min'_le _ _ (Finset.max'_mem _ h)
  · exact le_rfl

theorem intRangeMax_sub_intRangeMin {Γ : Type*} (f : Γ → ℤ)
    (hbdd : Bornology.IsBounded (Set.range f)) :
    intRangeMax f hbdd - intRangeMin f hbdd = (intRangeDiam f hbdd : ℤ) :=
  (Int.toNat_of_nonneg (sub_nonneg.mpr (intRangeMin_le_intRangeMax f hbdd))).symm

theorem le_intRangeMin_of_forall_le {Γ : Type*} [Nonempty Γ] {f : Γ → ℤ}
    (hbdd : Bornology.IsBounded (Set.range f)) {a : ℤ} (h : ∀ x : Γ, a ≤ f x) :
    a ≤ intRangeMin f hbdd := by
  obtain ⟨x, hx⟩ := intRangeMin_mem_range hbdd; exact hx ▸ h x

theorem intRangeMax_le_of_forall_le {Γ : Type*} [Nonempty Γ] {f : Γ → ℤ}
    (hbdd : Bornology.IsBounded (Set.range f)) {b : ℤ} (h : ∀ x : Γ, f x ≤ b) :
    intRangeMax f hbdd ≤ b := by
  obtain ⟨x, hx⟩ := intRangeMax_mem_range hbdd; exact hx ▸ h x

theorem intRangeDiam_eq_zero_iff {Γ : Type*} [Nonempty Γ] {f : Γ → ℤ}
    (hbdd : Bornology.IsBounded (Set.range f)) :
    intRangeDiam f hbdd = 0 ↔ ∀ x y : Γ, f x = f y := by
  refine ⟨fun h0 x y ↦ ?_, fun hconst ↦ ?_⟩
  · have hdiff := intRangeMax_sub_intRangeMin f hbdd; rw [h0, Nat.cast_zero] at hdiff
    have := intRangeMin_le hbdd x; have := le_intRangeMax hbdd x
    have := intRangeMin_le hbdd y; have := le_intRangeMax hbdd y; omega
  · obtain ⟨x₀⟩ := ‹Nonempty Γ›
    have := le_intRangeMin_of_forall_le hbdd (fun x ↦ (hconst x₀ x).le)
    have := intRangeMax_le_of_forall_le hbdd (fun x ↦ (hconst x x₀).le)
    have := intRangeMax_sub_intRangeMin f hbdd; omega

theorem isBounded_range_indicator_int {Γ : Type*} (A : Set Γ) :
    Bornology.IsBounded (Set.range (Set.indicator A (1 : Γ → ℤ))) :=
  (Metric.isBounded_Icc (0 : ℤ) 1).subset fun _ ⟨x, hx⟩ ↦ by
    rw [← hx]; by_cases h : x ∈ A <;> simp [h]

theorem intRangeDiam_indicator_le {Γ : Type*} (A : Set Γ) :
    intRangeDiam (Set.indicator A (1 : Γ → ℤ)) (isBounded_range_indicator_int A) ≤ 1 := by
  by_cases hne : Nonempty Γ
  · have := le_intRangeMin_of_forall_le (a := 0) (isBounded_range_indicator_int A) fun x ↦ by
      by_cases hx : x ∈ A <;> simp [hx]
    have := intRangeMax_le_of_forall_le (b := 1) (isBounded_range_indicator_int A) fun x ↦ by
      by_cases hx : x ∈ A <;> simp [hx]
    have := intRangeMax_sub_intRangeMin _ (isBounded_range_indicator_int A); omega
  · have hemp :
        ¬ (finite_range_of_isBounded_int (isBounded_range_indicator_int A)).toFinset.Nonempty :=
      fun ⟨_, hy⟩ ↦ let ⟨x, _⟩ := (Set.Finite.mem_toFinset _).mp hy; hne ⟨x⟩
    simp [intRangeDiam_def, intRangeMax_def, intRangeMin_def, dite_eq_right hemp]

theorem isBounded_range_cast_real {Γ : Type*} {f : Γ → ℤ}
    (hbdd : Bornology.IsBounded (Set.range f)) :
    Bornology.IsBounded (Set.range fun x : Γ ↦ (f x : ℝ)) :=
  (Metric.isBounded_Icc (intRangeMin f hbdd : ℝ) (intRangeMax f hbdd : ℝ)).subset fun _ ⟨x, hx⟩ ↦
    hx ▸ ⟨Int.cast_le.mpr (intRangeMin_le hbdd x), Int.cast_le.mpr (le_intRangeMax hbdd x)⟩

end IntRange

/-! ### 3. Torsion order product and tile dilation -/

section TorsionAndDilation

variable {Γ : Type*} [AddCommGroup Γ]

/-- Product of the additive orders of all torsion elements in the difference set `F - F`. -/
noncomputable def torsionOrderProd (F : Finset Γ) : ℕ :=
  ∏ x ∈ torsionPart (@Finset.image (Γ × Γ) Γ (Classical.decEq Γ) (fun p ↦ p.1 - p.2) (F ×ˢ F)),
    addOrderOf x
theorem torsionOrderProd_def (F : Finset Γ) :
    torsionOrderProd F =
      ∏ x ∈ torsionPart (@Finset.image (Γ × Γ) Γ (Classical.decEq Γ) (fun p ↦ p.1 - p.2)
        (F ×ˢ F)), addOrderOf x := by rfl

theorem torsionOrderProd_pos (F : Finset Γ) : 0 < torsionOrderProd F :=
  Finset.prod_pos fun _ hx ↦ addOrderOf_pos_iff.mpr (mem_torsionPart_iff.mp hx).2

theorem torsionOrderProd_ne_zero (F : Finset Γ) : torsionOrderProd F ≠ 0 :=
  (torsionOrderProd_pos F).ne'

theorem addOrderOf_dvd_torsionOrderProd {F : Finset Γ} {u v : Γ} (hu : u ∈ F) (hv : v ∈ F)
    (htor : IsOfFinAddOrder (u - v)) : addOrderOf (u - v) ∣ torsionOrderProd F :=
  Finset.dvd_prod_of_mem _ (mem_torsionPart_iff.mpr
    ⟨(@Finset.mem_image (Γ × Γ) Γ (Classical.decEq Γ) _ _ _).mpr
      ⟨(u, v), Finset.mem_product.mpr ⟨hu, hv⟩, rfl⟩, htor⟩)

theorem torsionOrderProd_eq_one_of_torsionFree [NoZeroSMulDivisors ℤ Γ] (F : Finset Γ) :
    torsionOrderProd F = 1 := by
  refine Finset.prod_eq_one fun x hx ↦ ?_
  obtain ⟨n, hn, hnx⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp (mem_torsionPart_iff.mp hx).2
  have hzx : (n : ℤ) • x = 0 := by simpa [natCast_zsmul] using hnx
  rw [(eq_zero_or_eq_zero_of_smul_eq_zero hzx).resolve_left (by omega), addOrderOf_zero]

/-- The `r`-dilated tile `r • F = {r • v | v ∈ F}` in an additive abelian group `Γ`. -/
noncomputable def dilateTile (r : ℕ) (F : Finset Γ) : Finset Γ :=
  @Finset.image Γ Γ (Classical.decEq Γ) (fun v ↦ r • v) F
theorem dilateTile_def (r : ℕ) (F : Finset Γ) :
    dilateTile r F = @Finset.image Γ Γ (Classical.decEq Γ) (fun v ↦ r • v) F := by rfl

@[simp, grind =]
theorem mem_dilateTile_iff {r : ℕ} {F : Finset Γ} {x : Γ} :
    x ∈ dilateTile r F ↔ ∃ v ∈ F, r • v = x :=
  @Finset.mem_image Γ Γ (Classical.decEq Γ) (fun v ↦ r • v) F x

theorem dilateTile_one (F : Finset Γ) : dilateTile 1 F = F := by ext x; simp

theorem dilateTile_mul (r s : ℕ) (F : Finset Γ) :
    dilateTile (r * s) F = dilateTile r (dilateTile s F) := by
  ext x; simp only [mem_dilateTile_iff]
  exact ⟨fun ⟨v, hv, hrv⟩ ↦ ⟨s • v, ⟨v, hv, rfl⟩, by rw [← mul_nsmul', hrv]⟩,
    fun ⟨_, ⟨v, hv, rfl⟩, hrv⟩ ↦ ⟨v, hv, by rw [mul_nsmul', hrv]⟩⟩

theorem zero_mem_dilateTile {r : ℕ} {F : Finset Γ} (h0 : (0 : Γ) ∈ F) :
    (0 : Γ) ∈ dilateTile r F :=
  mem_dilateTile_iff.mpr ⟨0, h0, smul_zero r⟩

theorem injOn_nsmul_of_coprime_torsionOrderProd {r : ℕ} {F : Finset Γ} (hr : r ≠ 0)
    (hcop : Nat.Coprime r (torsionOrderProd F)) :
    Set.InjOn (fun v : Γ ↦ r • v) (F : Set Γ) := by
  intro u hu v hv heq; dsimp only at heq
  have hsub : r • (u - v) = 0 := by rw [smul_sub, heq, sub_self]
  have htor : IsOfFinAddOrder (u - v) :=
    isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨r, Nat.pos_of_ne_zero hr, hsub⟩
  have hord1 : addOrderOf (u - v) = 1 := Nat.eq_one_of_dvd_one <|
    hcop.gcd_eq_one ▸ Nat.dvd_gcd (addOrderOf_dvd_of_nsmul_eq_zero hsub)
      (addOrderOf_dvd_torsionOrderProd (Finset.mem_coe.mp hu) (Finset.mem_coe.mp hv) htor)
  exact sub_eq_zero.mp (by rw [← one_nsmul (u - v), ← hord1, addOrderOf_nsmul_eq_zero])

theorem card_dilateTile_eq_of_coprime_torsionOrderProd {r : ℕ} {F : Finset Γ} (hr : r ≠ 0)
    (hcop : Nat.Coprime r (torsionOrderProd F)) : (dilateTile r F).card = F.card := by
  classical exact Finset.card_image_of_injOn (injOn_nsmul_of_coprime_torsionOrderProd hr hcop)

theorem finsetIndConv_dilateTile_eq_sum {R : Type*} [Semiring R] {r : ℕ} {F : Finset Γ}
    (hr : r ≠ 0) (hcop : Nat.Coprime r (torsionOrderProd F)) (f : Γ → R) (x : Γ) :
    finsetIndConv (dilateTile r F) f x = ∑ v ∈ F, f (x - r • v) := by
  classical
  exact Finset.sum_image (f := fun y ↦ f (x - y))
    (injOn_nsmul_of_coprime_torsionOrderProd hr hcop)

private theorem nsmul_eq_mod_addOrderOf (n : ℕ) (v : Γ) :
    n • v = (n % addOrderOf v) • v := by
  conv_lhs => rw [← Nat.div_add_mod n (addOrderOf v)]
  rw [add_nsmul, mul_nsmul, addOrderOf_nsmul_eq_zero, smul_zero, zero_add]

theorem nsmul_eq_self_of_mem_torsionPart {r : ℕ} {F : Finset Γ} (h0 : (0 : Γ) ∈ F)
    (hr : r ≡ 1 [MOD torsionOrderProd F]) {v : Γ} (hv : v ∈ torsionPart F) : r • v = v := by
  rcases mem_torsionPart_iff.mp hv with ⟨hvF, hvtor⟩
  have hdvd : addOrderOf v ∣ torsionOrderProd F := by
    simpa only [sub_zero] using addOrderOf_dvd_torsionOrderProd hvF h0 (by simpa using hvtor)
  rw [nsmul_eq_mod_addOrderOf r v, hr.of_dvd hdvd, ← nsmul_eq_mod_addOrderOf 1 v, one_nsmul]

theorem dilateTile_torsionPart_eq {r : ℕ} {F : Finset Γ} (h0 : (0 : Γ) ∈ F)
    (hr : r ≡ 1 [MOD torsionOrderProd F]) : dilateTile r (torsionPart F) = torsionPart F := by
  ext x; simp only [mem_dilateTile_iff]
  exact ⟨fun ⟨v, hv, hrv⟩ ↦ hrv ▸ (nsmul_eq_self_of_mem_torsionPart h0 hr hv).symm ▸ hv,
    fun hx ↦ ⟨x, hx, nsmul_eq_self_of_mem_torsionPart h0 hr hx⟩⟩

theorem torsionOrderProd_dilateTile_dvd {r : ℕ} (hr : r ≠ 0) (F : Finset Γ) :
    torsionOrderProd (dilateTile r F) ∣ torsionOrderProd F := by
  classical
  let D := torsionPart (@Finset.image (Γ × Γ) Γ (Classical.decEq Γ) (fun p ↦ p.1 - p.2) (F ×ˢ F))
  let D' := torsionPart (@Finset.image (Γ × Γ) Γ (Classical.decEq Γ) (fun p ↦ p.1 - p.2)
    (dilateTile r F ×ˢ dilateTile r F))
  have hpre : ∀ y ∈ D', ∃ x ∈ D, r • x = y := fun y hy ↦ by
    rcases mem_torsionPart_iff.mp hy with ⟨hyD, hytor⟩
    obtain ⟨⟨u', v'⟩, huv', rfl⟩ :=
      (@Finset.mem_image (Γ × Γ) Γ (Classical.decEq Γ) _ _ _).mp hyD
    rcases Finset.mem_product.mp huv' with ⟨hu', hv'⟩
    obtain ⟨u, hu, rfl⟩ := mem_dilateTile_iff.mp hu'
    obtain ⟨v, hv, rfl⟩ := mem_dilateTile_iff.mp hv'
    refine ⟨u - v, mem_torsionPart_iff.mpr ⟨(@Finset.mem_image (Γ × Γ) Γ (Classical.decEq Γ)
      _ _ _).mpr ⟨(u, v), Finset.mem_product.mpr ⟨hu, hv⟩, rfl⟩, ?_⟩, smul_sub r u v⟩
    obtain ⟨n, hn, hny⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp hytor
    dsimp only at hny; rw [← smul_sub] at hny
    exact isOfFinAddOrder_iff_nsmul_eq_zero.mpr
      ⟨n * r, Nat.mul_pos hn (Nat.pos_of_ne_zero hr), by rwa [mul_nsmul']⟩
  choose s hs_mem hs_eq using hpre
  let s' : Γ → Γ := fun y ↦ if hy : y ∈ D' then s y hy else 0
  have hs'_inj : Set.InjOn s' (D' : Set Γ) := fun y₁ hy₁ y₂ hy₂ h ↦ by
    have h₁ : y₁ ∈ D' := Finset.mem_coe.mp hy₁; have h₂ : y₂ ∈ D' := Finset.mem_coe.mp hy₂
    simp only [s', dite_eq_left h₁, dite_eq_left h₂] at h
    rw [← hs_eq y₁ h₁, ← hs_eq y₂ h₂, h]
  have hs'_sub : D'.image s' ⊆ D := fun x hx ↦ by
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
    simpa only [s', dite_eq_left hy] using hs_mem y hy
  have hdvd₁ : (∏ y ∈ D', addOrderOf y) ∣ (∏ y ∈ D', addOrderOf (s' y)) :=
    Finset.prod_dvd_prod_of_dvd _ _ fun y hy ↦ by
      simp only [s', dite_eq_left hy]
      refine addOrderOf_dvd_of_nsmul_eq_zero ?_
      calc addOrderOf (s y hy) • y = addOrderOf (s y hy) • (r • s y hy) :=
            congrArg (addOrderOf (s y hy) • ·) (hs_eq y hy).symm
        _ = r • (addOrderOf (s y hy) • s y hy) := by rw [← mul_nsmul', mul_comm, mul_nsmul']
        _ = 0 := by rw [addOrderOf_nsmul_eq_zero, smul_zero]
  exact hdvd₁.trans ((Finset.prod_image (f := addOrderOf) hs'_inj).symm ▸
    Finset.prod_dvd_prod_of_subset _ _ _ hs'_sub)

end TorsionAndDilation

/-! ### 4. Iterated convolution, Frobenius identity, and Lemma 3.2 (`main.tex:644-654`) -/

section DilationLemma

variable {Γ : Type*} [AddCommGroup Γ]

private def iterConv {R : Type*} [Semiring R] : ℕ → Finset Γ → (Γ → R) → (Γ → R)
  | 0, _, f => f
  | n + 1, F, f => finsetIndConv F (iterConv n F f)

private theorem iterConv_eq_const_mul_pow {R : Type*} [CommSemiring R] {F : Finset Γ}
    {f : Γ → R} {c : R} (hconv : finsetIndConv F f = fun _ ↦ c) :
    ∀ n : ℕ, iterConv (n + 1) F f = fun _ ↦ c * (F.card : R) ^ n
  | 0 => by simpa [iterConv] using hconv
  | n + 1 => by
    ext x; rw [iterConv, iterConv_eq_const_mul_pow hconv n, finsetIndConv_apply,
      Finset.sum_const, nsmul_eq_mul, pow_succ]; ring

private def shiftOp (R : Type*) [CommSemiring R] (v : Γ) : Module.End R (Γ → R) where
  toFun g x := g (x - v)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem shiftOp_mul {R : Type*} [CommSemiring R] (u v : Γ) :
    shiftOp R u * shiftOp R v = shiftOp R (u + v) := by
  ext g x; simp [shiftOp, sub_sub]

private theorem shiftOp_pow {R : Type*} [CommSemiring R] (v : Γ) :
    ∀ n : ℕ, (shiftOp R v) ^ n = shiftOp R (n • v)
  | 0 => by ext g x; simp [shiftOp]
  | n + 1 => by rw [pow_succ, shiftOp_pow v n, shiftOp_mul, succ_nsmul]

private theorem sum_shiftOp_pow_apply {R : Type*} [CommSemiring R] (F : Finset Γ) :
    ∀ (n : ℕ) (g : Γ → R), ((∑ v ∈ F, shiftOp R v) ^ n) g = iterConv n F g
  | 0, _ => rfl
  | n + 1, g => by
    rw [pow_succ', mul_apply_eq_comp, sum_shiftOp_pow_apply F n g, iterConv]
    ext x; simp [finsetIndConv_apply, shiftOp, LinearMap.sum_apply]

omit [AddCommGroup Γ] in
private theorem commute_add_pow_prime_zmod {p : ℕ} [Fact p.Prime]
    {A B : Module.End (ZMod p) (Γ → ZMod p)} (hAB : Commute A B) :
    (A + B) ^ p = A ^ p + B ^ p := by
  have hp : p.Prime := Fact.out
  have hbinom := hAB.add_pow p
  rw [Finset.sum_range_succ, Nat.choose_self, Nat.sub_self, pow_zero, mul_one, Nat.cast_one,
    mul_one] at hbinom
  cases p with
  | zero => exact absurd hp.ne_zero (by decide)
  | succ m =>
    rw [Finset.sum_range_succ'] at hbinom
    have hmid : ∑ k ∈ Finset.range m, A ^ (k + 1) * B ^ (m + 1 - (k + 1)) *
        ((m + 1).choose (k + 1) : Module.End (ZMod (m + 1)) (Γ → ZMod (m + 1))) = 0 := by
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      have hdvd : m + 1 ∣ (m + 1).choose (k + 1) :=
        hp.dvd_choose_self (Nat.succ_ne_zero k) (Nat.succ_lt_succ (Finset.mem_range.mp hk))
      rw [← map_natCast (algebraMap (ZMod (m + 1))
        (Module.End (ZMod (m + 1)) (Γ → ZMod (m + 1)))),
        (ZMod.natCast_eq_zero_iff _ _).mpr hdvd, map_zero, mul_zero]
    rw [hmid, zero_add, Nat.choose_zero_right, Nat.sub_zero, pow_zero, one_mul, Nat.cast_one,
      mul_one] at hbinom
    exact hbinom.trans (add_comm _ _)

private theorem sum_shiftOp_pow_prime_zmod {p : ℕ} [Fact p.Prime] (F : Finset Γ) :
    (∑ v ∈ F, shiftOp (ZMod p) v) ^ p = ∑ v ∈ F, shiftOp (ZMod p) (p • v) := by
  classical
  refine Finset.induction_on F (by simp [zero_pow (Fact.out : p.Prime).ne_zero]) ?_
  intro a s ha ih
  rw [Finset.sum_insert ha, Finset.sum_insert ha]
  have hcomm : Commute (shiftOp (ZMod p) a) (∑ v ∈ s, shiftOp (ZMod p) v) :=
    Commute.sum_right _ _ _ fun v _ ↦ by
      rw [Commute, SemiconjBy, shiftOp_mul, shiftOp_mul, add_comm]
  rw [commute_add_pow_prime_zmod hcomm, shiftOp_pow, ih]

private theorem intCast_iterConv {p : ℕ} (n : ℕ) (F : Finset Γ) (f : Γ → ℤ) (x : Γ) :
    ((iterConv n F f x : ℤ) : ZMod p) = iterConv n F (fun y ↦ (f y : ZMod p)) x := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    simp only [iterConv, finsetIndConv_apply, Int.cast_sum]
    exact Finset.sum_congr rfl fun y _ ↦ ih (x - y)

private theorem finsetIndConv_bounds (F : Finset Γ) {f : Γ → ℤ}
    (hbdd : Bornology.IsBounded (Set.range f)) (x : Γ) :
    (F.card : ℤ) * intRangeMin f hbdd ≤ finsetIndConv F f x ∧
      finsetIndConv F f x ≤ (F.card : ℤ) * intRangeMax f hbdd :=
  ⟨by simpa [Finset.sum_const, nsmul_eq_mul] using
      Finset.sum_le_sum fun y (_ : y ∈ F) ↦ intRangeMin_le hbdd (x - y),
   by simpa [Finset.sum_const, nsmul_eq_mul] using
      Finset.sum_le_sum fun y (_ : y ∈ F) ↦ le_intRangeMax hbdd (x - y)⟩

private theorem dilation_prime_step {F : Finset Γ} {ℓ : ℤ} {f : Γ → ℤ}
    (hbdd : Bornology.IsBounded (Set.range f)) (hconv : finsetIndConv F f = fun _ ↦ ℓ)
    {p : ℕ} (hp : p.Prime)
    (hcop : Nat.Coprime p
      (primeProdLe (intRangeDiam f hbdd * F.card) * torsionOrderProd F)) :
    finsetIndConv (dilateTile p F) f = fun _ ↦ ℓ := by
  have hcop₁ := hcop.coprime_mul_right_right
  have hcop₂ := hcop.coprime_mul_left_right
  have hcard := card_dilateTile_eq_of_coprime_torsionOrderProd hp.ne_zero hcop₂
  by_cases hdiam : intRangeDiam f hbdd = 0
  · have hconst := (intRangeDiam_eq_zero_iff hbdd).mp hdiam
    ext x
    have hℓ : ℓ = (F.card : ℤ) * f 0 := by
      rw [← congrFun hconv 0, finsetIndConv_apply,
        Finset.sum_congr rfl fun y _ ↦ hconst (0 - y) 0, Finset.sum_const, nsmul_eq_mul]
    rw [finsetIndConv_apply, Finset.sum_congr rfl fun y _ ↦ hconst (x - y) 0, Finset.sum_const,
      nsmul_eq_mul, hcard, hℓ]
  · by_cases hFne : F.Nonempty
    · have hgt : intRangeDiam f hbdd * F.card < p := lt_of_prime_coprime_primeProdLe hp hcop₁
      have hcard_lt : F.card < p := lt_of_le_of_lt
        (Nat.le_mul_of_pos_left F.card (Nat.pos_of_ne_zero hdiam)) hgt
      have : Fact p.Prime := ⟨hp⟩
      have hcard_ne_zero : (F.card : ZMod p) ≠ 0 := by
        rw [Ne, ZMod.natCast_eq_zero_iff]
        exact Nat.not_dvd_of_pos_of_lt (Finset.card_pos.mpr hFne) hcard_lt
      ext x
      have hiter_int : iterConv p F f x = ℓ * (F.card : ℤ) ^ (p - 1) := by
        have hp1 : p - 1 + 1 = p := Nat.sub_add_cancel hp.one_lt.le
        simpa only [hp1] using congrFun (iterConv_eq_const_mul_pow hconv (p - 1)) x
      have hfrob : ((iterConv p F f x : ℤ) : ZMod p) =
          ((finsetIndConv (dilateTile p F) f x : ℤ) : ZMod p) := by
        rw [intCast_iterConv, ← sum_shiftOp_pow_apply, sum_shiftOp_pow_prime_zmod,
          LinearMap.sum_apply, Finset.sum_apply]
        simp only [shiftOp, LinearMap.coe_mk, AddHom.coe_mk]
        rw [finsetIndConv_dilateTile_eq_sum hp.ne_zero hcop₂, Int.cast_sum]
      have hmod : ((finsetIndConv (dilateTile p F) f x : ℤ) : ZMod p) = (ℓ : ZMod p) := by
        rw [← hfrob, hiter_int]; push_cast
        rw [ZMod.pow_card_sub_one_eq_one hcard_ne_zero, mul_one]
      have hdvd : (p : ℤ) ∣ finsetIndConv (dilateTile p F) f x - ℓ :=
        (ZMod.intCast_eq_intCast_iff_dvd_sub ℓ _ p).mp hmod.symm
      have hℓ_b := congrFun hconv 0 ▸ finsetIndConv_bounds F hbdd 0
      have hdil_b := hcard ▸ finsetIndConv_bounds (dilateTile p F) hbdd x
      have habs : |finsetIndConv (dilateTile p F) f x - ℓ| < (p : ℤ) := by
        have hbound : (F.card : ℤ) * (intRangeMax f hbdd - intRangeMin f hbdd) < (p : ℤ) := by
          rw [intRangeMax_sub_intRangeMin f hbdd, mul_comm]; exact_mod_cast hgt
        rw [abs_lt]; constructor <;> linarith [hℓ_b.1, hℓ_b.2, hdil_b.1, hdil_b.2]
      exact sub_eq_zero.mp (Int.eq_zero_of_abs_lt_dvd hdvd habs)
    · rw [Finset.not_nonempty_iff_eq_empty] at hFne
      subst hFne; ext x; simpa [dilateTile_def] using congrFun hconv x

private theorem dilation_lemma_coprime_aux :
    ∀ (r : ℕ) {F : Finset Γ} {ℓ : ℤ} {f : Γ → ℤ}
      (hbdd : Bornology.IsBounded (Set.range f))
      (_ : finsetIndConv F f = fun _ ↦ ℓ) (_ : 1 ≤ r)
      (_ : Nat.Coprime r (primeProdLe (intRangeDiam f hbdd * F.card) * torsionOrderProd F)),
      finsetIndConv (dilateTile r F) f = fun _ ↦ ℓ := by
  intro r
  induction r using Nat.strong_induction_on with
  | ind r ih =>
    intro F ℓ f hbdd hconv hr hcop
    by_cases hr1 : r = 1
    · subst hr1; rwa [dilateTile_one]
    · have hp : r.minFac.Prime := Nat.minFac_prime hr1
      obtain ⟨m, hm⟩ := Nat.minFac_dvd r
      have hm_pos : 1 ≤ m := by
        rcases Nat.eq_zero_or_pos m with rfl | hmpos
        · simp at hm; omega
        · exact hmpos
      have hm_lt : m < r := by have := hp.one_lt; nlinarith
      have hp_cop := hcop.coprime_dvd_left ⟨m, hm⟩
      have hm_cop := hcop.coprime_dvd_left ⟨r.minFac, by rw [mul_comm]; exact hm⟩
      have hconv_p := dilation_prime_step hbdd hconv hp hp_cop
      have hcard_p := card_dilateTile_eq_of_coprime_torsionOrderProd hp.ne_zero
        hp_cop.coprime_mul_left_right
      have hm_cop' : Nat.Coprime m
          (primeProdLe (intRangeDiam f hbdd * (dilateTile r.minFac F).card) *
            torsionOrderProd (dilateTile r.minFac F)) := by
        rw [hcard_p]
        exact hm_cop.coprime_dvd_right (mul_dvd_mul_left _
          (torsionOrderProd_dilateTile_dvd hp.ne_zero F))
      have hconv_mp := ih m hm_lt hbdd hconv_p hm_pos hm_cop'
      rwa [← dilateTile_mul, mul_comm, ← hm] at hconv_mp

/-- Coprime dilation lemma: if `f : Γ → ℤ` is bounded and `1_F * f = ℓ`, then
`1_{r • F} * f = ℓ` for every positive integer `r` coprime to
`primeProdLe (intRangeDiam f hbdd * F.card) * torsionOrderProd F`. -/
theorem dilation_lemma_coprime {F : Finset Γ} {ℓ : ℤ} {f : Γ → ℤ}
    (hbdd : Bornology.IsBounded (Set.range f))
    (hconv : finsetIndConv F f = fun _ ↦ ℓ) {r : ℕ} (hr : 1 ≤ r)
    (hcop : Nat.Coprime r
      (primeProdLe (intRangeDiam f hbdd * F.card) * torsionOrderProd F)) :
    finsetIndConv (dilateTile r F) f = fun _ ↦ ℓ :=
  dilation_lemma_coprime_aux r hbdd hconv hr hcop

private theorem coprime_of_modEq_one {r q : ℕ} (h : r ≡ 1 [MOD q]) : Nat.Coprime r q := by
  rw [Nat.Coprime, Nat.gcd_comm, Nat.gcd_rec, h, ← Nat.gcd_rec, Nat.gcd_comm, Nat.gcd_one_left]

/-- Dilation lemma: if `f : Γ → ℤ` is bounded and `1_F * f = ℓ`, then `1_{r • F} * f = ℓ` for
every positive integer `r ≡ 1 [MOD q]`, where
`q = primeProdLe (intRangeDiam f hbdd * F.card) * torsionOrderProd F`. -/
theorem dilation_lemma {F : Finset Γ} {ℓ : ℤ} {f : Γ → ℤ}
    (hbdd : Bornology.IsBounded (Set.range f))
    (hconv : finsetIndConv F f = fun _ ↦ ℓ) {r : ℕ} (hr : 1 ≤ r)
    (hmod : r ≡ 1 [MOD (primeProdLe (intRangeDiam f hbdd * F.card) * torsionOrderProd F)]) :
    finsetIndConv (dilateTile r F) f = fun _ ↦ ℓ :=
  dilation_lemma_coprime hbdd hconv hr (coprime_of_modEq_one hmod)

/-- **Dilation lemma in a `ℤ`-torsion-free abelian group** (`torsionOrderProd F = 1`):
if `f : Γ → ℤ` is bounded and `1_F * f = ℓ`, then `1_{r • F} * f = ℓ` for every positive integer
`r ≡ 1 [MOD primeProdLe (intRangeDiam f hbdd * F.card)]`. -/
theorem dilation_lemma_torsionFree [NoZeroSMulDivisors ℤ Γ] {F : Finset Γ} {ℓ : ℤ} {f : Γ → ℤ}
    (hbdd : Bornology.IsBounded (Set.range f))
    (hconv : finsetIndConv F f = fun _ ↦ ℓ) {r : ℕ} (hr : 1 ≤ r)
    (hmod : r ≡ 1 [MOD primeProdLe (intRangeDiam f hbdd * F.card)]) :
    finsetIndConv (dilateTile r F) f = fun _ ↦ ℓ :=
  dilation_lemma hbdd hconv hr (by rwa [torsionOrderProd_eq_one_of_torsionFree, mul_one])

end DilationLemma

end Papers.arxiv_2301_11255
