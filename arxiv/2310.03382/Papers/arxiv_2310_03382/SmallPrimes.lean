module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christian Elsholtz, Jakob Führer, Erik
   Füredi, Benedek Kovács, Péter Pál Pach, Dániel Gábor Simon, Nóra Velich, "Maximal
   line-free sets in $\mathbb{F}_p^n$", arXiv:2310.03382, https://arxiv.org/abs/2310.03382, DOI:
   https://doi.org/10.1007/s10998-024-00617-x. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2310_03382.Defs
import PaperLib.Combinatorics.Design.AffineBlocking.PlaneBound
import PaperLib.Combinatorics.Design.AffineBlocking.DoubleBlocking
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.Dimension.FreeAndStrongRankCondition
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Small-Prime Three-Dimensional Bounds for Progression-Free Sets in $\mathbb{F}_p^3$

Exact planar progression-free values ($r_5(\mathbb{F}_5^2) = 16$, $r_4(\mathbb{F}_5^2) = 11$,
$r_7(\mathbb{F}_7^2) = 36$, $r_6(\mathbb{F}_7^2) = 29$), planar $i$-line double-counting
identities and incidence bounds, the three-dimensional upper bounds $r_5(\mathbb{F}_5^3) < 74$ and
$r_7(\mathbb{F}_7^3) < 243$, and the explicit $70$-point line-free configuration in
$\mathbb{F}_5^3$ yielding $r_5(\mathbb{F}_5^3) \ge 70$ and $\alpha_5 \ge 4.121$, all proved under
standard Lean axioms.
-/

public section

namespace Papers.arxiv_2310_03382

open PaperLib.AffineBlocking
open scoped Papers.arxiv_2310_03382

/-! ### Normalized Planar Lines and Exact Planar Extremal Values -/

private def normNormals2D (p : ℕ) [NeZero p] : Finset (Fin 2 → ZMod p) :=
  insert ![0, 1] (Finset.univ.image fun b : ZMod p ↦ ![1, b])

private lemma mem_normNormals2D_iff {p : ℕ} [NeZero p] {a : Fin 2 → ZMod p} :
    a ∈ normNormals2D p ↔ a = ![0, 1] ∨ ∃ b : ZMod p, ![1, b] = a := by
  simp [normNormals2D]

private lemma card_normNormals2D (p : ℕ) [Fact p.Prime] :
    (normNormals2D p).card = p + 1 := by
  rw [normNormals2D, Finset.card_insert_of_notMem]
  · rw [Finset.card_image_of_injective]
    · simp
    · intro b₁ b₂ h
      simpa using congr_fun h 1
  · simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists]
    intro b h
    have h0 : (1 : ZMod p) = 0 := congr_fun h 0
    exact one_ne_zero h0

private lemma ne_zero_of_mem_normNormals2D {p : ℕ} [Fact p.Prime] {a : Fin 2 → ZMod p}
    (ha : a ∈ normNormals2D p) : a ≠ 0 := by
  rcases mem_normNormals2D_iff.mp ha with rfl | ⟨b, rfl⟩
  · intro h; exact one_ne_zero (congr_fun h 1)
  · intro h; exact one_ne_zero (congr_fun h 0)

private lemma exists_normNormal2D_affineHyperplane {p : ℕ} [Fact p.Prime]
    {L : AffineSubspace (ZMod p) (Fin 2 → ZMod p)} (hL : (L : Set (Fin 2 → ZMod p)).Nonempty)
    (hdim : Module.finrank (ZMod p) L.direction = 1) :
    ∃ a ∈ normNormals2D p, ∃ c : ZMod p, L = affineHyperplane a c := by
  have hcodim : IsCodimAffineSubspace (ZMod p) 1 L :=
    isCodimAffineSubspace_fin_iff.mpr ⟨hL, by omega⟩
  obtain ⟨a, ha, c, rfl⟩ := isCodimAffineSubspace_one_iff_exists_affineHyperplane.mp hcodim
  by_cases ha0 : a 0 = 0
  · have ha1 : a 1 ≠ 0 := fun h1 ↦ ha (funext fun i ↦ by fin_cases i <;> assumption)
    refine ⟨![0, 1], mem_normNormals2D_iff.mpr (Or.inl rfl), (a 1)⁻¹ * c, ?_⟩
    ext x
    simp only [mem_affineHyperplane_iff, Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, ha0, zero_mul, zero_add, one_mul]
    exact ⟨fun hx ↦ by rw [← hx, inv_mul_cancel_left₀ ha1],
      fun hx ↦ by rw [hx, mul_inv_cancel_left₀ ha1]⟩
  · refine ⟨![1, (a 0)⁻¹ * a 1], mem_normNormals2D_iff.mpr (Or.inr ⟨_, rfl⟩),
      (a 0)⁻¹ * c, ?_⟩
    ext x
    simp only [mem_affineHyperplane_iff, Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, one_mul]
    constructor
    · intro hx
      have hmul := congr_arg ((a 0)⁻¹ * ·) hx
      rw [mul_add, ← mul_assoc, inv_mul_cancel₀ ha0, one_mul, ← mul_assoc] at hmul
      exact hmul
    · intro hx
      have hmul : a 0 * (x 0 + (a 0)⁻¹ * a 1 * x 1) = a 0 * ((a 0)⁻¹ * c) :=
        congr_arg (a 0 * ·) hx
      rw [mul_add, ← mul_assoc, ← mul_assoc, mul_inv_cancel₀ ha0, one_mul,
        mul_inv_cancel_left₀ ha0] at hmul
      exact hmul

private lemma affineHyperplane_inj_normNormals2D {p : ℕ} [Fact p.Prime]
    {a₁ a₂ : Fin 2 → ZMod p} (ha₁ : a₁ ∈ normNormals2D p) (ha₂ : a₂ ∈ normNormals2D p)
    {c₁ c₂ : ZMod p}
    (heq : affineHyperplane a₁ c₁ = affineHyperplane a₂ c₂) :
    a₁ = a₂ ∧ c₁ = c₂ := by
  have hmem : ∀ x : Fin 2 → ZMod p,
      a₁ 0 * x 0 + a₁ 1 * x 1 = c₁ ↔ a₂ 0 * x 0 + a₂ 1 * x 1 = c₂ := fun x ↦ by
    simpa [mem_affineHyperplane_iff, Fin.sum_univ_two] using
      SetLike.ext_iff.mp heq x
  rcases mem_normNormals2D_iff.mp ha₁ with rfl | ⟨b₁, rfl⟩ <;>
    rcases mem_normNormals2D_iff.mp ha₂ with rfl | ⟨b₂, rfl⟩
  · have hc := (hmem ![0, c₁]).mp (by simp)
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, mul_zero, zero_add, one_mul] at hc
    exact ⟨rfl, hc⟩
  · have h1 := (hmem ![0, c₁]).mp (by simp)
    have h2 := (hmem ![1, c₁]).mp (by simp)
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, mul_zero, zero_add, mul_one] at h1 h2
    exact (one_ne_zero (by linear_combination h2 - h1 : (1 : ZMod p) = 0)).elim
  · have h1 := (hmem ![0, c₂]).mpr (by simp)
    have h2 := (hmem ![1, c₂]).mpr (by simp)
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, mul_zero, zero_add, mul_one] at h1 h2
    exact (one_ne_zero (by linear_combination h2 - h1 : (1 : ZMod p) = 0)).elim
  · have hc := (hmem ![c₁, 0]).mp (by simp)
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, one_mul, mul_zero, add_zero] at hc
    subst hc
    have hb := (hmem ![c₁ - b₁, 1]).mp (by simp)
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, one_mul, mul_one] at hb
    have hb_eq : b₁ = b₂ := by linear_combination -hb
    subst hb_eq
    exact ⟨rfl, rfl⟩

private lemma isAPFree_pred_prime_fin_two_of_normNormals {p : ℕ} [Fact p.Prime] (hp : 3 ≤ p)
    {S : Finset (Fin 2 → ZMod p)}
    (h : ∀ a ∈ normNormals2D p, ∀ c : ZMod p,
      (S.filter fun x ↦ a 0 * x 0 + a 1 * x 1 = c).card ≤ p - 2) :
    IsAPFree (p - 1) (S : Set (Fin 2 → ZMod p)) := by
  rw [isAPFree_pred_prime_iff_forall_affineLine_ncard_le hp]
  intro L hL
  obtain ⟨hL_ne, hdim⟩ := isAffineLine_iff.mp hL
  obtain ⟨a, ha, c, rfl⟩ := exists_normNormal2D_affineHyperplane hL_ne hdim
  have hset : ((affineHyperplane a c : Set (Fin 2 → ZMod p)) ∩ (S : Set _)) =
      ((S.filter fun x ↦ a 0 * x 0 + a 1 * x 1 = c : Finset _) : Set _) := by
    ext x; simp [mem_affineHyperplane_iff, Fin.sum_univ_two, and_comm]
  rw [hset, Set.ncard_coe_finset]
  exact h a ha c

/-- In $\mathbb{F}_p^2$ for prime $p \ge 3$, every $(p - 1)$-progression-free set has cardinality
at most $p^2 - 3p + 1$. -/
theorem maxAPFreeCard_pred_prime_two_le {p : ℕ} [Fact p.Prime] (hp : 3 ≤ p) :
    maxAPFreeCard (p - 1) 2 (ZMod p) ≤ p ^ 2 - 3 * p + 1 := by
  rw [maxAPFreeCard_le_iff]
  intro S hS
  exact card_le_of_inter_line_le_sub_two hp
    ((isAPFree_pred_prime_iff_forall_affineLine_ncard_le hp).mp hS)

/-- Exact planar line-free value $r_5(\mathbb{F}_5^2) = 16$. -/
theorem maxAPFreeCard_five_two : maxAPFreeCard 5 2 (ZMod 5) = 16 := by
  simpa using maxAPFreeCard_prime_two 5

private def witnessFourFiveTwo : Finset (Fin 2 → ZMod 5) :=
  {![0, 0], ![0, 1], ![0, 2], ![1, 0], ![1, 1], ![1, 2],
   ![2, 0], ![2, 1], ![2, 3], ![3, 2], ![3, 3]}

/-- Exact planar $4$-progression-free value $r_4(\mathbb{F}_5^2) = 11$. -/
theorem maxAPFreeCard_four_five_two : maxAPFreeCard 4 2 (ZMod 5) = 11 := by
  have hcard : witnessFourFiveTwo.card = 11 := by decide
  have hlines : ∀ a ∈ normNormals2D 5, ∀ c : ZMod 5,
      (witnessFourFiveTwo.filter fun x ↦ a 0 * x 0 + a 1 * x 1 = c).card ≤ 5 - 2 := by decide
  refine le_antisymm (by simpa using maxAPFreeCard_pred_prime_two_le (p := 5) (by decide)) ?_
  exact hcard ▸ (isAPFree_pred_prime_fin_two_of_normNormals (p := 5) (by decide)
    hlines).card_le_maxAPFreeCard

/-- Exact planar line-free value $r_7(\mathbb{F}_7^2) = 36$. -/
theorem maxAPFreeCard_seven_two : maxAPFreeCard 7 2 (ZMod 7) = 36 := by
  simpa using maxAPFreeCard_prime_two 7

private def witnessSixSevenTwo : Finset (Fin 2 → ZMod 7) :=
  {![0, 0], ![0, 1], ![0, 2], ![0, 3], ![0, 4], ![1, 0], ![1, 1], ![1, 2], ![1, 3], ![1, 4],
   ![2, 0], ![2, 1], ![2, 2], ![2, 3], ![2, 5], ![3, 0], ![3, 1], ![3, 2], ![3, 4], ![3, 5],
   ![4, 0], ![4, 1], ![4, 3], ![4, 4], ![4, 5], ![5, 2], ![5, 3], ![5, 4], ![5, 5]}

/-- Exact planar $6$-progression-free value $r_6(\mathbb{F}_7^2) = 29$. -/
theorem maxAPFreeCard_six_seven_two : maxAPFreeCard 6 2 (ZMod 7) = 29 := by
  have hcard : witnessSixSevenTwo.card = 29 := by decide
  have hlines : ∀ a ∈ normNormals2D 7, ∀ c : ZMod 7,
      (witnessSixSevenTwo.filter fun x ↦ a 0 * x 0 + a 1 * x 1 = c).card ≤ 7 - 2 := by decide
  refine le_antisymm (by simpa using maxAPFreeCard_pred_prime_two_le (p := 7) (by decide)) ?_
  exact hcard ▸ (isAPFree_pred_prime_fin_two_of_normNormals (p := 7) (by decide)
    hlines).card_le_maxAPFreeCard

/-! ### Planar $i$-Line Double-Counting Identities and Incidence Bounds -/

private def lines2D (p : ℕ) [NeZero p] : Finset ((Fin 2 → ZMod p) × ZMod p) :=
  normNormals2D p ×ˢ Finset.univ

private def secantCard2D {p : ℕ} (P : Finset (Fin 2 → ZMod p))
    (ac : (Fin 2 → ZMod p) × ZMod p) : ℕ :=
  (P.filter fun x ↦ ac.1 0 * x 0 + ac.1 1 * x 1 = ac.2).card

private def lineCount2D {p : ℕ} [NeZero p] (P : Finset (Fin 2 → ZMod p)) (i : ℕ) : ℕ :=
  ((lines2D p).filter fun ac ↦ secantCard2D P ac = i).card

private lemma card_lines2D (p : ℕ) [Fact p.Prime] :
    (lines2D p).card = p * (p + 1) := by
  rw [lines2D, Finset.card_product, card_normNormals2D, Finset.card_univ, ZMod.card, mul_comm]

private lemma card_filter_normNormal2D {p : ℕ} [Fact p.Prime] {a : Fin 2 → ZMod p}
    (ha : a ∈ normNormals2D p) (c : ZMod p) :
    ((Finset.univ : Finset (Fin 2 → ZMod p)).filter
      fun x ↦ a 0 * x 0 + a 1 * x 1 = c).card = p := by
  rcases mem_normNormals2D_iff.mp ha with rfl | ⟨b, rfl⟩
  · refine (Finset.card_bij (fun x _ ↦ x 0)
      (fun _ _ ↦ Finset.mem_univ (α := ZMod p) _) ?_ ?_).trans (by simp)
    · intro x₁ hx₁ x₂ hx₂ h0
      have h1 : x₁ 1 = c := by simpa using (Finset.mem_filter.mp hx₁).2
      have h2 : x₂ 1 = c := by simpa using (Finset.mem_filter.mp hx₂).2
      ext i; fin_cases i
      · exact h0
      · exact h1.trans h2.symm
    · intro t _
      exact ⟨![t, c], Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩, rfl⟩
  · refine (Finset.card_bij (fun x _ ↦ x 1)
      (fun _ _ ↦ Finset.mem_univ (α := ZMod p) _) ?_ ?_).trans (by simp)
    · intro x₁ hx₁ x₂ hx₂ h1
      have e1 : x₁ 0 + b * x₁ 1 = c := by simpa using (Finset.mem_filter.mp hx₁).2
      have e2 : x₂ 0 + b * x₂ 1 = c := by simpa using (Finset.mem_filter.mp hx₂).2
      have h0 : x₁ 0 = x₂ 0 := by rw [h1] at e1; linear_combination e1 - e2
      ext i; fin_cases i
      · exact h0
      · exact h1
    · intro t _
      exact ⟨![c - b * t, t], Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩, rfl⟩

private lemma secantCard2D_lt_of_isAPFree {p : ℕ} [Fact p.Prime]
    {P : Finset (Fin 2 → ZMod p)} (hP : IsAPFree p (P : Set (Fin 2 → ZMod p)))
    {ac : (Fin 2 → ZMod p) × ZMod p} (hac : ac ∈ lines2D p) : secantCard2D P ac < p := by
  have ha_mem : ac.1 ∈ normNormals2D p := (Finset.mem_product.mp hac).1
  have ha : ac.1 ≠ 0 := ne_zero_of_mem_normNormals2D ha_mem
  have hL : IsAffineLine (ZMod p) (affineHyperplane ac.1 ac.2) :=
    isCodimAffineSubspace_one_fin_two_iff_isAffineLine.mp
      (isCodimAffineSubspace_one_affineHyperplane ha ac.2)
  have hnotsub := (isAPFree_prime_iff_isLineFree.mp hP) _ hL
  obtain ⟨x₀, hx₀L, hx₀P⟩ := Set.not_subset.mp hnotsub
  let F : Finset (Fin 2 → ZMod p) :=
    Finset.univ.filter fun x ↦ ac.1 0 * x 0 + ac.1 1 * x 1 = ac.2
  have hsub : P.filter (fun x ↦ ac.1 0 * x 0 + ac.1 1 * x 1 = ac.2) ⊂ F := by
    rw [Finset.ssubset_iff_subset_ne]
    refine ⟨fun x hx ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ x, (Finset.mem_filter.mp hx).2⟩,
      fun heq ↦ hx₀P ?_⟩
    have hx₀F : x₀ ∈ F := Finset.mem_filter.mpr ⟨Finset.mem_univ x₀, by
      simpa [mem_affineHyperplane_iff, Fin.sum_univ_two] using hx₀L⟩
    exact (Finset.mem_filter.mp (heq ▸ hx₀F)).1
  exact (Finset.card_lt_card hsub).trans_eq (card_filter_normNormal2D ha_mem ac.2)

private lemma sum_lineCount2D {p : ℕ} [Fact p.Prime] {P : Finset (Fin 2 → ZMod p)}
    (hP : IsAPFree p (P : Set (Fin 2 → ZMod p))) :
    ∑ i ∈ Finset.range p, lineCount2D P i = p * (p + 1) := by
  have hmaps : ∀ ac ∈ lines2D p, secantCard2D P ac ∈ Finset.range p := fun ac hac ↦
    Finset.mem_range.mpr (secantCard2D_lt_of_isAPFree hP hac)
  simpa only [lineCount2D, card_lines2D] using (Finset.card_eq_sum_card_fiberwise hmaps).symm

private lemma sum_mul_lineCount2D {p : ℕ} [Fact p.Prime] {P : Finset (Fin 2 → ZMod p)}
    (hP : IsAPFree p (P : Set (Fin 2 → ZMod p))) :
    ∑ i ∈ Finset.range p, i * lineCount2D P i = (p + 1) * P.card := by
  have hmaps : ∀ ac ∈ lines2D p, secantCard2D P ac ∈ Finset.range p := fun ac hac ↦
    Finset.mem_range.mpr (secantCard2D_lt_of_isAPFree hP hac)
  have hfib : (∑ i ∈ Finset.range p, ∑ ac ∈ (lines2D p).filter (fun ac ↦ secantCard2D P ac = i),
      secantCard2D P ac) = ∑ ac ∈ lines2D p, secantCard2D P ac :=
    Finset.sum_fiberwise_of_maps_to hmaps _
  have hlhs : (∑ i ∈ Finset.range p, i * lineCount2D P i) =
      ∑ ac ∈ lines2D p, secantCard2D P ac := by
    rw [← hfib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hconst : ∀ ac ∈ (lines2D p).filter (fun ac ↦ secantCard2D P ac = i),
        secantCard2D P ac = i := fun _ hac ↦ (Finset.mem_filter.mp hac).2
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul, mul_comm, lineCount2D]
  rw [hlhs, lines2D, Finset.sum_product]
  have hinner : ∀ a ∈ normNormals2D p, (∑ c : ZMod p, secantCard2D P (a, c)) = P.card := fun a _ ↦
    (Finset.card_eq_sum_card_fiberwise
      (f := fun x : Fin 2 → ZMod p ↦ a 0 * x 0 + a 1 * x 1) (s := P) (t := Finset.univ)
      (fun _ _ ↦ Finset.mem_univ _)).symm
  rw [Finset.sum_congr rfl hinner, Finset.sum_const, card_normNormals2D, smul_eq_mul]

private lemma existsUnique_normNormal2D_through_pair {p : ℕ} [Fact p.Prime]
    {x y : Fin 2 → ZMod p} (hxy : x ≠ y) :
    ∃! a : Fin 2 → ZMod p, a ∈ normNormals2D p ∧
      a 0 * x 0 + a 1 * x 1 = a 0 * y 0 + a 1 * y 1 := by
  by_cases hd1 : y 1 - x 1 = 0
  · have hy1 : y 1 = x 1 := sub_eq_zero.mp hd1
    have hd0 : y 0 - x 0 ≠ 0 := fun h0 ↦ hxy (funext fun i ↦ by
      fin_cases i
      · exact (sub_eq_zero.mp h0).symm
      · exact hy1.symm)
    refine ⟨![0, 1], ⟨mem_normNormals2D_iff.mpr (Or.inl rfl), by simp [hy1]⟩, ?_⟩
    rintro a ⟨ha, heq⟩
    rcases mem_normNormals2D_iff.mp ha with rfl | ⟨b, rfl⟩
    · rfl
    · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, one_mul, hy1] at heq
      exact (hd0 (by linear_combination -heq)).elim
  · let b₀ : ZMod p := -(y 1 - x 1)⁻¹ * (y 0 - x 0)
    refine ⟨![1, b₀], ⟨mem_normNormals2D_iff.mpr (Or.inr ⟨b₀, rfl⟩), ?_⟩, ?_⟩
    · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, one_mul]
      have hcalc : b₀ * (y 1 - x 1) = -(y 0 - x 0) := by
        simp only [b₀, neg_mul, mul_assoc]
        rw [mul_comm (y 0 - x 0), ← mul_assoc, inv_mul_cancel₀ hd1, one_mul]
      linear_combination -hcalc
    · rintro a ⟨ha, heq⟩
      rcases mem_normNormals2D_iff.mp ha with rfl | ⟨b, rfl⟩
      · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, zero_mul, zero_add, one_mul] at heq
        exact (hd1 (by linear_combination -heq)).elim
      · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, one_mul] at heq
        have hbd : b * (y 1 - x 1) = -(y 0 - x 0) := by linear_combination -heq
        have hb_eq : b = b₀ := by
          rw [← mul_one b, ← mul_inv_cancel₀ hd1, ← mul_assoc, hbd]
          simp only [b₀]; ring
        rw [hb_eq]

private lemma mul_self_sub_eq_mul_pred (k : ℕ) : k * k - k = k * (k - 1) := by
  rcases k with _ | k
  · rfl
  · simp [Nat.mul_succ]

private lemma sum_choose_two_lineCount2D {p : ℕ} [Fact p.Prime] {P : Finset (Fin 2 → ZMod p)}
    (hP : IsAPFree p (P : Set (Fin 2 → ZMod p))) :
    ∑ i ∈ Finset.range p, (i * (i - 1) / 2) * lineCount2D P i = P.card * (P.card - 1) / 2 := by
  have hmaps : ∀ ac ∈ lines2D p, secantCard2D P ac ∈ Finset.range p := fun ac hac ↦
    Finset.mem_range.mpr (secantCard2D_lt_of_isAPFree hP hac)
  have hoff_sum : (∑ ac ∈ lines2D p, secantCard2D P ac * (secantCard2D P ac - 1)) =
      P.card * (P.card - 1) := by
    calc
      (∑ ac ∈ lines2D p, secantCard2D P ac * (secantCard2D P ac - 1))
        = ∑ ac ∈ lines2D p, (P.offDiag.filter fun xy ↦
            ac.1 0 * xy.1 0 + ac.1 1 * xy.1 1 = ac.2 ∧
            ac.1 0 * xy.2 0 + ac.1 1 * xy.2 1 = ac.2).card :=
          Finset.sum_congr rfl fun ac _ ↦ by
            have hset : (P.offDiag.filter fun xy ↦ ac.1 0 * xy.1 0 + ac.1 1 * xy.1 1 = ac.2 ∧
                ac.1 0 * xy.2 0 + ac.1 1 * xy.2 1 = ac.2) =
                (P.filter fun x ↦ ac.1 0 * x 0 + ac.1 1 * x 1 = ac.2).offDiag := by
              ext ⟨x, y⟩; simp only [Finset.mem_filter, Finset.mem_offDiag]; tauto
            rw [hset, Finset.offDiag_card, mul_self_sub_eq_mul_pred]; rfl
      _ = ∑ xy ∈ P.offDiag, ((lines2D p).filter fun ac ↦
            ac.1 0 * xy.1 0 + ac.1 1 * xy.1 1 = ac.2 ∧
            ac.1 0 * xy.2 0 + ac.1 1 * xy.2 1 = ac.2).card := by
          simp_rw [Finset.card_filter]; exact Finset.sum_comm
      _ = ∑ _xy ∈ P.offDiag, 1 := Finset.sum_congr rfl fun ⟨x, y⟩ hxy ↦ by
          obtain ⟨a, ⟨ha, heq⟩, huniq⟩ :=
            existsUnique_normNormal2D_through_pair (Finset.mem_offDiag.mp hxy).2.2
          refine Finset.card_eq_one.mpr ⟨(a, a 0 * x 0 + a 1 * x 1), ?_⟩
          ext ⟨a', c'⟩; simp only [Finset.mem_filter, lines2D, Finset.mem_product,
            Finset.mem_univ, and_true, Finset.mem_singleton, Prod.mk.injEq]
          refine ⟨fun ⟨ha', h1, h2⟩ ↦ ?_, fun h ↦ by
            rcases h with ⟨rfl, rfl⟩; exact ⟨ha, rfl, heq.symm⟩⟩
          have ha_eq := huniq a' ⟨ha', h1.trans h2.symm⟩; exact ⟨ha_eq, (ha_eq ▸ h1).symm⟩
      _ = P.card * (P.card - 1) := by
          rw [Finset.sum_const, smul_eq_mul, mul_one, Finset.offDiag_card,
            mul_self_sub_eq_mul_pred]
  have hord : (∑ i ∈ Finset.range p, i * (i - 1) * lineCount2D P i) = P.card * (P.card - 1) := by
    rw [← hoff_sum, ← Finset.sum_fiberwise_of_maps_to hmaps
      (fun ac ↦ secantCard2D P ac * (secantCard2D P ac - 1))]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hconst : ∀ ac ∈ (lines2D p).filter (fun ac ↦ secantCard2D P ac = i),
        secantCard2D P ac * (secantCard2D P ac - 1) = i * (i - 1) := fun _ hac ↦ by
      rw [(Finset.mem_filter.mp hac).2]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul, mul_comm, lineCount2D]
  have htwo_lhs : 2 * (∑ i ∈ Finset.range p, (i * (i - 1) / 2) * lineCount2D P i) =
      ∑ i ∈ Finset.range p, i * (i - 1) * lineCount2D P i := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← mul_assoc, Nat.two_mul_div_two_of_even (Nat.even_mul_pred_self i)]
  have htwo_rhs : 2 * (P.card * (P.card - 1) / 2) = P.card * (P.card - 1) :=
    Nat.two_mul_div_two_of_even (Nat.even_mul_pred_self P.card)
  omega

private lemma lineCount2D_four_le_of_le_fifteen {P : Finset (Fin 2 → ZMod 5)} (hm : P.card ≤ 15) :
    lineCount2D P 4 ≤ P.card := by
  have hp5 : Fact (Nat.Prime 5) := ⟨by decide⟩
  set F4 := (lines2D 5).filter fun ac ↦ secantCard2D P ac = 4
  have hpt : ∀ x ∈ P, (F4.filter fun ac ↦ ac.1 0 * x 0 + ac.1 1 * x 1 = ac.2).card ≤ 4 := by
    intro x hxP
    let A4 := (normNormals2D 5).filter fun a ↦ secantCard2D P (a, a 0 * x 0 + a 1 * x 1) = 4
    have hcard_eq : (F4.filter fun ac ↦ ac.1 0 * x 0 + ac.1 1 * x 1 = ac.2).card = A4.card := by
      refine Finset.card_bij (fun ac _ ↦ ac.1) ?_ ?_ ?_
      · intro ac hac
        obtain ⟨hacF4, hxc⟩ := Finset.mem_filter.mp hac
        obtain ⟨hacL, hsec⟩ := Finset.mem_filter.mp hacF4
        exact Finset.mem_filter.mpr ⟨(Finset.mem_product.mp hacL).1, hxc.symm ▸ hsec⟩
      · intro ac₁ hac₁ ac₂ hac₂ ha_eq
        ext1; · exact ha_eq
        exact (Finset.mem_filter.mp hac₁).2.symm.trans (ha_eq ▸ (Finset.mem_filter.mp hac₂).2)
      · intro a ha; obtain ⟨haN, hsec⟩ := Finset.mem_filter.mp ha
        exact ⟨(a, a 0 * x 0 + a 1 * x 1), Finset.mem_filter.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨haN, Finset.mem_univ _⟩, hsec⟩, rfl⟩,
          rfl⟩
    rw [hcard_eq]
    have hsum_erase : (∑ a ∈ normNormals2D 5,
        (secantCard2D P (a, a 0 * x 0 + a 1 * x 1) - 1)) = P.card - 1 := by
      calc
        (∑ a ∈ normNormals2D 5, (secantCard2D P (a, a 0 * x 0 + a 1 * x 1) - 1))
          = ∑ a ∈ normNormals2D 5, ((P.erase x).filter fun y ↦
              a 0 * y 0 + a 1 * y 1 = a 0 * x 0 + a 1 * x 1).card :=
            Finset.sum_congr rfl fun a _ ↦ by
              have hset : ((P.erase x).filter fun y ↦
                  a 0 * y 0 + a 1 * y 1 = a 0 * x 0 + a 1 * x 1) =
                  (P.filter fun y ↦ a 0 * y 0 + a 1 * y 1 = a 0 * x 0 + a 1 * x 1).erase x := by
                ext y; simp only [Finset.mem_filter, Finset.mem_erase]; tauto
              have hmem : x ∈ P.filter fun y ↦ a 0 * y 0 + a 1 * y 1 = a 0 * x 0 + a 1 * x 1 :=
                Finset.mem_filter.mpr ⟨hxP, rfl⟩
              rw [hset, Finset.card_erase_of_mem hmem]; rfl
        _ = ∑ y ∈ P.erase x, ((normNormals2D 5).filter fun a ↦
              a 0 * y 0 + a 1 * y 1 = a 0 * x 0 + a 1 * x 1).card := by
            simp_rw [Finset.card_filter]; exact Finset.sum_comm
        _ = ∑ _y ∈ P.erase x, 1 := Finset.sum_congr rfl fun y hy ↦ by
            obtain ⟨a, ⟨ha, heq⟩, huniq⟩ :=
              existsUnique_normNormal2D_through_pair (Finset.mem_erase.mp hy).1
            refine Finset.card_eq_one.mpr ⟨a, ?_⟩
            ext a'; simp only [Finset.mem_filter, Finset.mem_singleton]
            exact ⟨fun h ↦ huniq a' h, fun h ↦ h ▸ ⟨ha, heq⟩⟩
        _ = P.card - 1 := by
            rw [Finset.sum_const, smul_eq_mul, mul_one, Finset.card_erase_of_mem hxP]
    have hsum_ge : 3 * A4.card ≤ ∑ a ∈ normNormals2D 5,
        (secantCard2D P (a, a 0 * x 0 + a 1 * x 1) - 1) := by
      calc 3 * A4.card = ∑ _a ∈ A4, 3 := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
        _ = ∑ a ∈ A4, (secantCard2D P (a, a 0 * x 0 + a 1 * x 1) - 1) :=
          Finset.sum_congr rfl fun a ha ↦ by rw [(Finset.mem_filter.mp ha).2]
        _ ≤ ∑ a ∈ normNormals2D 5, (secantCard2D P (a, a 0 * x 0 + a 1 * x 1) - 1) :=
          Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
    omega
  have hinc : 4 * F4.card = ∑ x ∈ P,
      (F4.filter fun ac ↦ ac.1 0 * x 0 + ac.1 1 * x 1 = ac.2).card := by
    have hs : (∑ ac ∈ F4, (P.filter fun x ↦ ac.1 0 * x 0 + ac.1 1 * x 1 = ac.2).card) =
        4 * F4.card := by
      have hcongr : (∑ ac ∈ F4, (P.filter fun x ↦ ac.1 0 * x 0 + ac.1 1 * x 1 = ac.2).card) =
          ∑ _ac ∈ F4, 4 := Finset.sum_congr rfl fun ac hac ↦ (Finset.mem_filter.mp hac).2
      rw [hcongr, Finset.sum_const, smul_eq_mul, mul_comm]
    rw [← hs]; simp_rw [Finset.card_filter]; exact Finset.sum_comm
  have hle : (∑ x ∈ P, (F4.filter fun ac ↦ ac.1 0 * x 0 + ac.1 1 * x 1 = ac.2).card) ≤
      ∑ _x ∈ P, 4 := Finset.sum_le_sum hpt
  rw [Finset.sum_const, smul_eq_mul, mul_comm, ← hinc] at hle; change F4.card ≤ P.card; omega

private lemma ncard_secantLines_plane_eq_lineCount2D {p n : ℕ} [Fact p.Prime]
    {S : Finset (Fin n → ZMod p)} {H : AffineSubspace (ZMod p) (Fin n → ZMod p)}
    (φ : (Fin 2 → ZMod p) →ᵃ[ZMod p] (Fin n → ZMod p)) (hφ_inj : Function.Injective φ)
    (hφ_range : Set.range φ = (H : Set (Fin n → ZMod p))) (r : ℕ) :
    Set.ncard {L : AffineSubspace (ZMod p) (Fin n → ZMod p) |
      (L : Set (Fin n → ZMod p)).Nonempty ∧ Module.finrank (ZMod p) L.direction = 1 ∧ L ≤ H ∧
      Set.ncard ((L : Set (Fin n → ZMod p)) ∩ (S : Set (Fin n → ZMod p))) = r} =
      lineCount2D (Finset.univ.filter fun x ↦ φ x ∈ S) r := by
  classical
  set P : Finset (Fin 2 → ZMod p) := Finset.univ.filter fun x ↦ φ x ∈ S
  set F := (lines2D p).filter fun ac ↦ secantCard2D P ac = r
  set T : Set (AffineSubspace (ZMod p) (Fin n → ZMod p)) :=
    {L | (L : Set (Fin n → ZMod p)).Nonempty ∧ Module.finrank (ZMod p) L.direction = 1 ∧ L ≤ H ∧
      Set.ncard ((L : Set (Fin n → ZMod p)) ∩ (S : Set (Fin n → ZMod p))) = r}
  have hlin_inj : Function.Injective φ.linear := fun v₁ v₂ hv ↦ by
    have h0 := φ.map_vadd 0 v₁; have h1 := φ.map_vadd 0 v₂; rw [hv, ← h1] at h0
    simpa [vadd_eq_add] using hφ_inj h0
  let Φ : (Fin 2 → ZMod p) × ZMod p → AffineSubspace (ZMod p) (Fin n → ZMod p) :=
    fun ac ↦ (affineHyperplane ac.1 ac.2).map φ
  have hΦ_inj : Set.InjOn Φ (F : Set _) := fun ac₁ hac₁ ac₂ hac₂ heq ↦ by
    have hdot_eq : affineHyperplane ac₁.1 ac₁.2 = affineHyperplane ac₂.1 ac₂.2 :=
      AffineSubspace.coe_injective (hφ_inj.image_injective
        (by simpa [Φ, AffineSubspace.coe_map] using congr_arg SetLike.coe heq))
    obtain ⟨h1, h2⟩ := affineHyperplane_inj_normNormals2D
      (Finset.mem_product.mp (Finset.mem_filter.mp hac₁).1).1
      (Finset.mem_product.mp (Finset.mem_filter.mp hac₂).1).1 hdot_eq
    exact Prod.ext h1 h2
  have hdim_map : ∀ L₀ : AffineSubspace (ZMod p) (Fin 2 → ZMod p),
      Module.finrank (ZMod p) (L₀.map φ).direction = Module.finrank (ZMod p) L₀.direction :=
    fun L₀ ↦ by
      rw [AffineSubspace.map_direction]
      have hrng : L₀.direction.map φ.linear =
          LinearMap.range (φ.linear.comp L₀.direction.subtype) := by
        rw [LinearMap.range_comp, Submodule.range_subtype]
      rw [hrng, ← LinearEquiv.finrank_eq (LinearEquiv.ofInjective _
        fun u v huv ↦ L₀.direction.subtype_injective (hlin_inj huv))]
  have hinter_map : ∀ L₀ : AffineSubspace (ZMod p) (Fin 2 → ZMod p),
      φ '' ((L₀ : Set (Fin 2 → ZMod p)) ∩ (P : Set (Fin 2 → ZMod p))) =
        ((L₀.map φ : AffineSubspace _ _) : Set (Fin n → ZMod p)) ∩ (S : Set (Fin n → ZMod p)) :=
    fun L₀ ↦ by
      ext y; simp only [Set.mem_image, Set.mem_inter_iff, AffineSubspace.coe_map, Finset.mem_coe,
        P, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun ⟨x, ⟨hxL, hxS⟩, hy⟩ ↦ ⟨⟨x, hxL, hy⟩, hy ▸ hxS⟩,
        fun ⟨⟨x, hxL, hy⟩, hyS⟩ ↦ ⟨x, ⟨hxL, hy.symm ▸ hyS⟩, hy⟩⟩
  have hΦ_img : ((F.image Φ : Finset _) : Set _) = T := by
    rw [Finset.coe_image]; ext L; constructor
    · rintro ⟨ac, hacF, rfl⟩
      obtain ⟨hacL, hsec⟩ := Finset.mem_filter.mp hacF
      have ha0 := ne_zero_of_mem_normNormals2D (Finset.mem_product.mp hacL).1
      set L₀ := affineHyperplane ac.1 ac.2 with hL₀_def
      have hcodim₀ := isCodimAffineSubspace_one_affineHyperplane ha0 ac.2
      have hL₀ := hcodim₀.nonempty
      have hdim₀ : Module.finrank (ZMod p) L₀.direction = 1 := by
        have hd := hcodim₀.finrank_direction
        rw [Module.finrank_fin_fun, ← hL₀_def] at hd; omega
      have hleH : L₀.map φ ≤ H := by
        change ((L₀.map φ : AffineSubspace _ _) : Set (Fin n → ZMod p)) ⊆ (H : Set _)
        rw [AffineSubspace.coe_map, ← hφ_range]; exact Set.image_subset_range _ _
      have hncard : Set.ncard
          (((L₀.map φ : AffineSubspace _ _) : Set (Fin n → ZMod p)) ∩ (S : Set _)) = r := by
        rw [← hinter_map L₀, Set.ncard_image_of_injective _ hφ_inj]
        have hsetP : ((L₀ : Set (Fin 2 → ZMod p)) ∩ (P : Set (Fin 2 → ZMod p))) =
            ((P.filter fun x ↦ ac.1 0 * x 0 + ac.1 1 * x 1 = ac.2 : Finset _) : Set _) := by
          ext x; simp [L₀, mem_affineHyperplane_iff, Fin.sum_univ_two, and_comm]
        rw [hsetP, Set.ncard_coe_finset]; exact hsec
      exact ⟨by rw [AffineSubspace.coe_map]; exact hL₀.image φ, (hdim_map L₀).trans hdim₀,
        hleH, hncard⟩
    · rintro ⟨hL, hdim, hLH, hncard⟩
      set L₀ := L.comap φ
      have hmap_eq : L₀.map φ = L := AffineSubspace.coe_injective (by
        rw [AffineSubspace.coe_map, AffineSubspace.coe_comap, Set.image_preimage_eq_iff, hφ_range]
        exact hLH)
      have hL₀ : (L₀ : Set (Fin 2 → ZMod p)).Nonempty := by
        obtain ⟨y, hyL⟩ := hL; obtain ⟨x, rfl⟩ : y ∈ Set.range φ := hφ_range.symm ▸ hLH hyL
        exact ⟨x, hyL⟩
      obtain ⟨a, ha, c, hdot⟩ :=
        exists_normNormal2D_affineHyperplane hL₀ (by rw [← hdim_map L₀, hmap_eq]; exact hdim)
      have hsec : secantCard2D P (a, c) = r := by
        have hsetP : ((L₀ : Set (Fin 2 → ZMod p)) ∩ (P : Set (Fin 2 → ZMod p))) =
            ((P.filter fun x ↦ a 0 * x 0 + a 1 * x 1 = c : Finset _) : Set _) := by
          rw [hdot]; ext x
          simp [mem_affineHyperplane_iff, Fin.sum_univ_two, and_comm]
        have hn := hncard
        rw [← hmap_eq, ← hinter_map L₀, Set.ncard_image_of_injective _ hφ_inj, hsetP,
          Set.ncard_coe_finset] at hn
        exact hn
      exact ⟨(a, c), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨ha, Finset.mem_univ c⟩, hsec⟩,
        by change (affineHyperplane a c).map φ = L; rw [← hdot, hmap_eq]⟩
  change Set.ncard T = F.card
  rw [← hΦ_img, Set.ncard_coe_finset, Finset.card_image_of_injOn hΦ_inj]

private lemma exists_planar_preimage_and_lineCount {p n : ℕ} [Fact p.Prime]
    {S : Finset (Fin n → ZMod p)} (hS : IsAPFree p (S : Set (Fin n → ZMod p)))
    {H : AffineSubspace (ZMod p) (Fin n → ZMod p)} (hH : (H : Set (Fin n → ZMod p)).Nonempty)
    (hdim : Module.finrank (ZMod p) H.direction = 2) :
    ∃ P : Finset (Fin 2 → ZMod p), IsAPFree p (P : Set (Fin 2 → ZMod p)) ∧
      P.card = Set.ncard ((H : Set (Fin n → ZMod p)) ∩ (S : Set (Fin n → ZMod p))) ∧
      ∀ r : ℕ, Set.ncard {L : AffineSubspace (ZMod p) (Fin n → ZMod p) |
        (L : Set (Fin n → ZMod p)).Nonempty ∧ Module.finrank (ZMod p) L.direction = 1 ∧ L ≤ H ∧
        Set.ncard ((L : Set (Fin n → ZMod p)) ∩ (S : Set (Fin n → ZMod p))) = r} =
        lineCount2D P r := by
  obtain ⟨φ, hφ_inj, hφ_range⟩ := exists_affineMap_injective_range_eq hH hdim
  let P : Finset (Fin 2 → ZMod p) := Finset.univ.filter fun x ↦ φ x ∈ S
  have hP_card : P.card =
      Set.ncard ((H : Set (Fin n → ZMod p)) ∩ (S : Set (Fin n → ZMod p))) := by
    have himg : φ '' (P : Set (Fin 2 → ZMod p)) =
        (H : Set (Fin n → ZMod p)) ∩ (S : Set (Fin n → ZMod p)) := by
      ext y; simp only [Set.mem_image, Finset.mem_coe, P, Finset.mem_filter, Finset.mem_univ,
        true_and, Set.mem_inter_iff]
      exact ⟨fun ⟨x, hxS, hy⟩ ↦ ⟨hφ_range ▸ ⟨x, hy⟩, hy ▸ hxS⟩,
        fun ⟨hyH, hyS⟩ ↦ let ⟨x, hx⟩ := hφ_range.symm ▸ hyH; ⟨x, hx.symm ▸ hyS, hx⟩⟩
    rw [← himg, Set.ncard_image_of_injective _ hφ_inj, Set.ncard_coe_finset]
  exact ⟨P, isAPFree_preimage_affine_injective hS φ hφ_inj, hP_card,
    ncard_secantLines_plane_eq_lineCount2D φ hφ_inj hφ_range⟩

/-- Every plane in $\mathbb{F}_5^3$ containing $16$ points of a $5$-progression-free set contains
at least $12$ $4$-lines. -/
theorem plane_sixteen_fourLines_ge_twelve {S : Finset (Fin 3 → ZMod 5)}
    (hS : IsAPFree 5 (S : Set (Fin 3 → ZMod 5)))
    {H : AffineSubspace (ZMod 5) (Fin 3 → ZMod 5)} (hH : (H : Set (Fin 3 → ZMod 5)).Nonempty)
    (hdim : Module.finrank (ZMod 5) H.direction = 2)
    (hcard : Set.ncard ((H : Set (Fin 3 → ZMod 5)) ∩ (S : Set (Fin 3 → ZMod 5))) = 16) :
    12 ≤ Set.ncard {L : AffineSubspace (ZMod 5) (Fin 3 → ZMod 5) |
      (L : Set (Fin 3 → ZMod 5)).Nonempty ∧ Module.finrank (ZMod 5) L.direction = 1 ∧ L ≤ H ∧
      Set.ncard ((L : Set (Fin 3 → ZMod 5)) ∩ (S : Set (Fin 3 → ZMod 5))) = 4} := by
  obtain ⟨P, hP, hPcard, hlines⟩ := exists_planar_preimage_and_lineCount hS hH hdim
  rw [hlines 4]
  have hlin := sum_mul_lineCount2D hP; have hqua := sum_choose_two_lineCount2D hP
  rw [hPcard, hcard] at hlin hqua
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add] at hlin hqua
  omega

/-- For $m \in \{14, 15\}$, every plane in $\mathbb{F}_5^3$ containing $m$ points of a
$5$-progression-free set contains at most $m$ $4$-lines. -/
theorem plane_fourteen_fifteen_fourLines_le {S : Finset (Fin 3 → ZMod 5)}
    (hS : IsAPFree 5 (S : Set (Fin 3 → ZMod 5)))
    {H : AffineSubspace (ZMod 5) (Fin 3 → ZMod 5)} (hH : (H : Set (Fin 3 → ZMod 5)).Nonempty)
    (hdim : Module.finrank (ZMod 5) H.direction = 2) {m : ℕ} (hm : m ∈ ({14, 15} : Set ℕ))
    (hcard : Set.ncard ((H : Set (Fin 3 → ZMod 5)) ∩ (S : Set (Fin 3 → ZMod 5))) = m) :
    Set.ncard {L : AffineSubspace (ZMod 5) (Fin 3 → ZMod 5) |
      (L : Set (Fin 3 → ZMod 5)).Nonempty ∧ Module.finrank (ZMod 5) L.direction = 1 ∧ L ≤ H ∧
      Set.ncard ((L : Set (Fin 3 → ZMod 5)) ∩ (S : Set (Fin 3 → ZMod 5))) = 4} ≤ m := by
  obtain ⟨P, _, hPcard, hlines⟩ := exists_planar_preimage_and_lineCount hS hH hdim
  rw [hlines 4]
  have hm_le : P.card ≤ 15 := by
    rw [hPcard, hcard]; rcases Set.mem_insert_iff.mp hm with rfl | hm'; · omega
    · rw [Set.mem_singleton_iff.mp hm']
  exact (lineCount2D_four_le_of_le_fifteen hm_le).trans_eq (hPcard.trans hcard)

/-- In $\mathbb{F}_7^3$, for any $7$-progression-free set $S$ and plane $H$, $H$ contains at least
$18$ $6$-lines when $|H \cap S| = 36$, and at most $33$, $30$, or $28$ $6$-lines when
$|H \cap S|$ equals $35$, $34$, or $33$, respectively; moreover $r_7(\mathbb{F}_7^2) = 36$ and
$r_6(\mathbb{F}_7^2) = 29$. -/
theorem plane_seven_sixLines_bounds {S : Finset (Fin 3 → ZMod 7)}
    (hS : IsAPFree 7 (S : Set (Fin 3 → ZMod 7)))
    {H : AffineSubspace (ZMod 7) (Fin 3 → ZMod 7)} (hH : (H : Set (Fin 3 → ZMod 7)).Nonempty)
    (hdim : Module.finrank (ZMod 7) H.direction = 2) :
    (Set.ncard ((H : Set (Fin 3 → ZMod 7)) ∩ (S : Set (Fin 3 → ZMod 7))) = 36 →
      18 ≤ Set.ncard {L : AffineSubspace (ZMod 7) (Fin 3 → ZMod 7) |
        (L : Set (Fin 3 → ZMod 7)).Nonempty ∧ Module.finrank (ZMod 7) L.direction = 1 ∧ L ≤ H ∧
        Set.ncard ((L : Set (Fin 3 → ZMod 7)) ∩ (S : Set (Fin 3 → ZMod 7))) = 6}) ∧
    (Set.ncard ((H : Set (Fin 3 → ZMod 7)) ∩ (S : Set (Fin 3 → ZMod 7))) = 35 →
      Set.ncard {L : AffineSubspace (ZMod 7) (Fin 3 → ZMod 7) |
        (L : Set (Fin 3 → ZMod 7)).Nonempty ∧ Module.finrank (ZMod 7) L.direction = 1 ∧ L ≤ H ∧
        Set.ncard ((L : Set (Fin 3 → ZMod 7)) ∩ (S : Set (Fin 3 → ZMod 7))) = 6} ≤ 33) ∧
    (Set.ncard ((H : Set (Fin 3 → ZMod 7)) ∩ (S : Set (Fin 3 → ZMod 7))) = 34 →
      Set.ncard {L : AffineSubspace (ZMod 7) (Fin 3 → ZMod 7) |
        (L : Set (Fin 3 → ZMod 7)).Nonempty ∧ Module.finrank (ZMod 7) L.direction = 1 ∧ L ≤ H ∧
        Set.ncard ((L : Set (Fin 3 → ZMod 7)) ∩ (S : Set (Fin 3 → ZMod 7))) = 6} ≤ 30) ∧
    (Set.ncard ((H : Set (Fin 3 → ZMod 7)) ∩ (S : Set (Fin 3 → ZMod 7))) = 33 →
      Set.ncard {L : AffineSubspace (ZMod 7) (Fin 3 → ZMod 7) |
        (L : Set (Fin 3 → ZMod 7)).Nonempty ∧ Module.finrank (ZMod 7) L.direction = 1 ∧ L ≤ H ∧
        Set.ncard ((L : Set (Fin 3 → ZMod 7)) ∩ (S : Set (Fin 3 → ZMod 7))) = 6} ≤ 28) ∧
    maxAPFreeCard 7 2 (ZMod 7) = 36 ∧ maxAPFreeCard 6 2 (ZMod 7) = 29 := by
  obtain ⟨P, hP, hPcard, hlines⟩ := exists_planar_preimage_and_lineCount hS hH hdim
  have hsub := sum_lineCount2D hP
  have hlin := sum_mul_lineCount2D hP
  have hqua := sum_choose_two_lineCount2D hP
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
    at hsub hlin hqua
  rw [hlines 6]
  refine ⟨fun h36 ↦ ?_, fun h35 ↦ ?_, fun h34 ↦ ?_, fun h33 ↦ ?_,
    maxAPFreeCard_seven_two, maxAPFreeCard_six_seven_two⟩
  · rw [hPcard, h36] at hlin hqua; omega
  · rw [hPcard, h35] at hlin hqua; omega
  · rw [hPcard, h34] at hlin hqua; omega
  · rw [hPcard, h33] at hlin hqua; omega

/-! ### Three-Dimensional Pencil and Incidence Framework -/

private def dot3 {p : ℕ} (a x : Fin 3 → ZMod p) : ZMod p :=
  a 0 * x 0 + a 1 * x 1 + a 2 * x 2

private def cross3 {p : ℕ} (u v : Fin 3 → ZMod p) : Fin 3 → ZMod p :=
  ![u 1 * v 2 - u 2 * v 1, u 2 * v 0 - u 0 * v 2, u 0 * v 1 - u 1 * v 0]

private def planeCard {p : ℕ} (S : Finset (Fin 3 → ZMod p)) (a : Fin 3 → ZMod p)
    (c : ZMod p) : ℕ :=
  (S.filter fun x ↦ dot3 a x = c).card

private lemma ncard_affineHyperplane_inter_eq_planeCard {p : ℕ} [Fact p.Prime]
    (S : Finset (Fin 3 → ZMod p)) (a : Fin 3 → ZMod p) (c : ZMod p) :
    Set.ncard ((affineHyperplane a c : Set (Fin 3 → ZMod p)) ∩
      (S : Set (Fin 3 → ZMod p))) = planeCard S a c := by
  have hset : ((affineHyperplane a c : Set (Fin 3 → ZMod p)) ∩ (S : Set _)) =
      ((S.filter fun x ↦ dot3 a x = c : Finset _) : Set _) := by
    ext x
    rw [Set.mem_inter_iff, SetLike.mem_coe, mem_affineHyperplane_iff,
      Fin.sum_univ_three, Finset.mem_coe, Finset.mem_coe, Finset.mem_filter, dot3]
    exact and_comm
  rw [hset, Set.ncard_coe_finset]; rfl

private lemma affineHyperplane3D_plane {p : ℕ} [Fact p.Prime] {a : Fin 3 → ZMod p}
    (ha : a ≠ 0) (c : ZMod p) :
    (affineHyperplane a c : Set (Fin 3 → ZMod p)).Nonempty ∧
      Module.finrank (ZMod p) (affineHyperplane a c).direction = 2 := by
  have hcodim := isCodimAffineSubspace_one_affineHyperplane ha c
  have hd := hcodim.finrank_direction
  rw [Module.finrank_fin_fun] at hd
  exact ⟨hcodim.nonempty, by omega⟩

private def normNormals3D (p : ℕ) [NeZero p] : Finset (Fin 3 → ZMod p) :=
  insert ![0, 0, 1]
    ((Finset.univ.image fun c : ZMod p ↦ ![0, 1, c]) ∪
      ((Finset.univ ×ˢ Finset.univ).image fun bc : ZMod p × ZMod p ↦ ![1, bc.1, bc.2]))

private lemma mem_normNormals3D_iff {p : ℕ} [NeZero p] {a : Fin 3 → ZMod p} :
    a ∈ normNormals3D p ↔
      a = ![0, 0, 1] ∨ (∃ c : ZMod p, ![0, 1, c] = a) ∨
        ∃ b c : ZMod p, ![1, b, c] = a := by
  simp [normNormals3D]

private lemma ne_zero_of_mem_normNormals3D {p : ℕ} [Fact p.Prime] {a : Fin 3 → ZMod p}
    (ha : a ∈ normNormals3D p) : a ≠ 0 := by
  rcases mem_normNormals3D_iff.mp ha with rfl | ⟨c, rfl⟩ | ⟨b, c, rfl⟩
  · intro h; exact one_ne_zero (congr_fun h 2)
  · intro h; exact one_ne_zero (congr_fun h 1)
  · intro h; exact one_ne_zero (congr_fun h 0)

private def normalize3D {p : ℕ} (v : Fin 3 → ZMod p) : Fin 3 → ZMod p :=
  if v 0 ≠ 0 then (v 0)⁻¹ • v
  else if v 1 ≠ 0 then (v 1)⁻¹ • v
  else (v 2)⁻¹ • v

private lemma normalize3D_spec {p : ℕ} [Fact p.Prime] {v : Fin 3 → ZMod p} (hv : v ≠ 0) :
    normalize3D v ∈ normNormals3D p ∧ ∃ u : ZMod p, u ≠ 0 ∧ u • normalize3D v = v := by
  dsimp only [normalize3D]
  split_ifs with h0 h1
  · refine ⟨mem_normNormals3D_iff.mpr (Or.inr (Or.inr ⟨(v 0)⁻¹ * v 1, (v 0)⁻¹ * v 2, ?_⟩)),
      v 0, h0, smul_inv_smul₀ h0 v⟩
    ext i; fin_cases i <;> simp [inv_mul_cancel₀ h0]
  · push Not at h0
    refine ⟨mem_normNormals3D_iff.mpr (Or.inr (Or.inl ⟨(v 1)⁻¹ * v 2, ?_⟩)),
      v 1, h1, smul_inv_smul₀ h1 v⟩
    ext i; fin_cases i <;> simp [h0, inv_mul_cancel₀ h1]
  · push Not at h0 h1
    have h2 : v 2 ≠ 0 := fun h2 ↦ hv (funext fun i ↦ by fin_cases i <;> assumption)
    refine ⟨mem_normNormals3D_iff.mpr (Or.inl ?_), v 2, h2, smul_inv_smul₀ h2 v⟩
    ext i; fin_cases i <;> simp [h0, h1, inv_mul_cancel₀ h2]

private lemma smul_inj_normNormals3D {p : ℕ} [Fact p.Prime]
    {u₁ u₂ : ZMod p} (hu₁ : u₁ ≠ 0) {a₁ a₂ : Fin 3 → ZMod p}
    (ha₁ : a₁ ∈ normNormals3D p) (ha₂ : a₂ ∈ normNormals3D p)
    (heq : u₁ • a₁ = u₂ • a₂) : u₁ = u₂ ∧ a₁ = a₂ := by
  have h0 := congr_fun heq 0; have h1 := congr_fun heq 1; have h2 := congr_fun heq 2
  simp only [Pi.smul_apply, smul_eq_mul] at h0 h1 h2
  rcases mem_normNormals3D_iff.mp ha₁ with rfl | ⟨c₁, rfl⟩ | ⟨b₁, c₁, rfl⟩ <;>
    rcases mem_normNormals3D_iff.mp ha₂ with rfl | ⟨c₂, rfl⟩ | ⟨b₂, c₂, rfl⟩ <;>
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, mul_zero,
      mul_one] at h0 h1 h2
  · exact ⟨h2, rfl⟩
  · subst h1; exact (hu₁ (by simpa using h2)).elim
  · subst h0; exact (hu₁ (by simpa using h2)).elim
  · exact (hu₁ h1).elim
  · subst h1; rw [mul_left_cancel₀ hu₁ h2]; exact ⟨rfl, rfl⟩
  · subst h0; exact (hu₁ (by simpa using h1)).elim
  · exact (hu₁ h0).elim
  · exact (hu₁ h0).elim
  · subst h0; rw [mul_left_cancel₀ hu₁ h1, mul_left_cancel₀ hu₁ h2]; exact ⟨rfl, rfl⟩

private lemma mul_card_filter_normNormals3D {p : ℕ} [Fact p.Prime]
    (Q : (Fin 3 → ZMod p) → Prop) [DecidablePred Q]
    (hQ : ∀ u : ZMod p, u ≠ 0 → ∀ a : Fin 3 → ZMod p, Q (u • a) ↔ Q a) :
    (p - 1) * ((normNormals3D p).filter Q).card =
      (((Finset.univ : Finset (Fin 3 → ZMod p)).erase 0).filter Q).card := by
  let U : Finset (ZMod p) := Finset.univ.erase 0
  have hU : U.card = p - 1 := by simp [U, Finset.card_erase_of_mem]
  rw [← hU, ← Finset.card_product]
  refine Finset.card_bij (fun ua _ ↦ ua.1 • ua.2) ?_ ?_ ?_
  · intro ⟨u, a⟩ hua
    obtain ⟨hu, ha⟩ := Finset.mem_product.mp hua
    have hu0 : u ≠ 0 := (Finset.mem_erase.mp hu).1
    obtain ⟨haN, hQa⟩ := Finset.mem_filter.mp ha
    exact Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr
      ⟨smul_ne_zero hu0 (ne_zero_of_mem_normNormals3D haN), Finset.mem_univ _⟩,
      (hQ u hu0 a).mpr hQa⟩
  · intro ⟨u₁, a₁⟩ h₁ ⟨u₂, a₂⟩ h₂ heq
    obtain ⟨hu, ha⟩ := smul_inj_normNormals3D
      (Finset.mem_erase.mp (Finset.mem_product.mp h₁).1).1
      (Finset.mem_filter.mp (Finset.mem_product.mp h₁).2).1
      (Finset.mem_filter.mp (Finset.mem_product.mp h₂).2).1 heq
    exact Prod.ext hu ha
  · intro v hv
    obtain ⟨hv_er, hQv⟩ := Finset.mem_filter.mp hv
    obtain ⟨hn_mem, u, hu0, huv⟩ := normalize3D_spec (Finset.mem_erase.mp hv_er).1
    exact ⟨(u, normalize3D v),
      Finset.mem_product.mpr ⟨Finset.mem_erase.mpr ⟨hu0, Finset.mem_univ _⟩,
        Finset.mem_filter.mpr ⟨hn_mem, (hQ u hu0 _).mp (huv.symm ▸ hQv)⟩⟩, huv⟩

private lemma card_normNormals3D (p : ℕ) [Fact p.Prime] :
    (normNormals3D p).card = p ^ 2 + p + 1 := by
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  have hmul := mul_card_filter_normNormals3D (p := p) (fun _ ↦ True) (fun _ _ _ ↦ Iff.rfl)
  simp only [Finset.filter_true] at hmul
  have hrhs : ((Finset.univ : Finset (Fin 3 → ZMod p)).erase 0).card =
      (p - 1) * (p ^ 2 + p + 1) := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fun,
      ZMod.card, Fintype.card_fin]
    rcases p with _ | q
    · omega
    · simp only [Nat.add_sub_cancel]
      have hid : (q + 1) ^ 3 = q * ((q + 1) ^ 2 + (q + 1) + 1) + 1 := by ring
      omega
  rw [hrhs] at hmul; exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < p - 1) hmul

private lemma card_orth_normNormals3D {p : ℕ} [Fact p.Prime] {d : Fin 3 → ZMod p} (hd : d ≠ 0) :
    ((normNormals3D p).filter fun a ↦ dot3 a d = 0).card = p + 1 := by
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  have hmul := mul_card_filter_normNormals3D (fun a ↦ dot3 a d = 0) fun u hu0 a ↦ by
    have hscale : dot3 (u • a) d = u * dot3 a d := by simp [dot3]; ring
    rw [hscale, mul_eq_zero, or_iff_right hu0]
  obtain ⟨hH, hdim⟩ := affineHyperplane3D_plane hd 0
  obtain ⟨φ, hφ_inj, hφ_range⟩ := exists_affineMap_injective_range_eq hH hdim
  have hker_card : ((Finset.univ : Finset (Fin 3 → ZMod p)).filter
      fun v ↦ dot3 v d = 0).card = p ^ 2 := by
    have hcomm : (Finset.univ.filter fun v ↦ dot3 v d = 0) =
        Finset.univ.filter (fun v ↦ dot3 d v = 0) := Finset.filter_congr fun v _ ↦ by
      simp only [dot3]; rw [mul_comm (v 0), mul_comm (v 1), mul_comm (v 2)]
    rw [hcomm, ← planeCard, ← ncard_affineHyperplane_inter_eq_planeCard, Finset.coe_univ,
      Set.inter_univ, ← hφ_range, Set.ncard_range_of_injective hφ_inj,
      Nat.card_eq_fintype_card, Fintype.card_fun, ZMod.card, Fintype.card_fin]
  have hrhs : (((Finset.univ : Finset (Fin 3 → ZMod p)).erase 0).filter
      fun v ↦ dot3 v d = 0).card = (p - 1) * (p + 1) := by
    rw [Finset.filter_erase]
    have h0mem : (0 : Fin 3 → ZMod p) ∈
        (Finset.univ : Finset (Fin 3 → ZMod p)).filter (fun v ↦ dot3 v d = 0) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [dot3]⟩
    have her := Finset.card_erase_add_one h0mem
    have hsq : p ^ 2 - 1 = (p + 1) * (p - 1) := by simpa using Nat.sq_sub_sq p 1
    rw [hker_card] at her; rw [mul_comm]; omega
  rw [hrhs] at hmul; exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < p - 1) hmul

private lemma cross3_eq_zero_iff_smul {p : ℕ} [Fact p.Prime]
    {d w : Fin 3 → ZMod p} (hd : d ≠ 0) :
    cross3 d w = 0 ↔ ∃ t : ZMod p, w = t • d := by
  refine ⟨fun hcr ↦ ?_, fun ⟨t, h⟩ ↦ by subst h; ext i; fin_cases i <;> simp [cross3] <;> ring⟩
  have hc0 : d 1 * w 2 - d 2 * w 1 = 0 := congr_fun hcr 0
  have hc1 : d 2 * w 0 - d 0 * w 2 = 0 := congr_fun hcr 1
  have hc2 : d 0 * w 1 - d 1 * w 0 = 0 := congr_fun hcr 2
  have hrel : ∀ i j : Fin 3, d i * w j = w i * d j := fun i j ↦ by
    fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
    · ring
    · linear_combination hc2
    · linear_combination -hc1
    · linear_combination -hc2
    · ring
    · linear_combination hc0
    · linear_combination hc1
    · linear_combination -hc0
    · ring
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hd
  refine ⟨w i * (d i)⁻¹, funext fun j ↦ mul_left_cancel₀ hi ?_⟩
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [hrel i j, ← mul_assoc, ← mul_assoc, mul_right_comm (d i), mul_inv_cancel₀ hi, one_mul]

private lemma cross3_cross3_eq_zero {p : ℕ}
    {d w v : Fin 3 → ZMod p} (hvd : dot3 v d = 0) (hvw : dot3 v w = 0) :
    cross3 (cross3 d w) v = 0 := by
  simp only [dot3] at hvd hvw
  ext i; fin_cases i <;>
    simp only [cross3, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, Pi.zero_apply]
  · linear_combination w 0 * hvd - d 0 * hvw
  · linear_combination w 1 * hvd - d 1 * hvw
  · linear_combination w 2 * hvd - d 2 * hvw

private lemma card_orth_two_normNormals3D {p : ℕ} [Fact p.Prime]
    {d w : Fin 3 → ZMod p} (hd : d ≠ 0) (hw : ∀ t : ZMod p, w ≠ t • d) :
    ((normNormals3D p).filter fun a ↦ dot3 a d = 0 ∧ dot3 a w = 0).card = 1 := by
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  have hu_ne : cross3 d w ≠ 0 := fun h0 ↦
    let ⟨t, ht⟩ := (cross3_eq_zero_iff_smul hd).mp h0; hw t ht
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hu_ne
  have hmul := mul_card_filter_normNormals3D (fun a ↦ dot3 a d = 0 ∧ dot3 a w = 0)
    fun u hu0 a ↦ by
      have hs1 : dot3 (u • a) d = u * dot3 a d := by simp [dot3]; ring
      have hs2 : dot3 (u • a) w = u * dot3 a w := by simp [dot3]; ring
      rw [hs1, hs2, mul_eq_zero, mul_eq_zero, or_iff_right hu0, or_iff_right hu0]
  have hrhs : (((Finset.univ : Finset (Fin 3 → ZMod p)).erase 0).filter
      fun v ↦ dot3 v d = 0 ∧ dot3 v w = 0).card = p - 1 := by
    have hU : (Finset.univ.erase (0 : ZMod p)).card = p - 1 := by
      simp [Finset.card_erase_of_mem]
    rw [← hU]
    refine Finset.card_bij (fun v _ ↦ v i * ((cross3 d w) i)⁻¹) ?_ ?_ ?_
    · intro v hv
      obtain ⟨hv_er, hvd, hvw⟩ := Finset.mem_filter.mp hv
      obtain ⟨t, rfl⟩ := (cross3_eq_zero_iff_smul hu_ne).mp (cross3_cross3_eq_zero hvd hvw)
      have ht0 : t ≠ 0 := fun ht ↦ (Finset.mem_erase.mp hv_er).1 (by simp [ht])
      exact Finset.mem_erase.mpr ⟨by simp [mul_inv_cancel_right₀ hi, ht0], Finset.mem_univ _⟩
    · intro v₁ hv₁ v₂ hv₂ heq
      obtain ⟨_, h1d, h1w⟩ := Finset.mem_filter.mp hv₁
      obtain ⟨_, h2d, h2w⟩ := Finset.mem_filter.mp hv₂
      obtain ⟨t₁, rfl⟩ := (cross3_eq_zero_iff_smul hu_ne).mp (cross3_cross3_eq_zero h1d h1w)
      obtain ⟨t₂, rfl⟩ := (cross3_eq_zero_iff_smul hu_ne).mp (cross3_cross3_eq_zero h2d h2w)
      simp only [Pi.smul_apply, smul_eq_mul, mul_inv_cancel_right₀ hi] at heq; rw [heq]
    · intro t ht
      have ht0 : t ≠ 0 := (Finset.mem_erase.mp ht).1
      refine ⟨t • cross3 d w, Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr
        ⟨smul_ne_zero ht0 hu_ne, Finset.mem_univ _⟩, by simp [dot3, cross3]; ring,
        by simp [dot3, cross3]; ring⟩, by simp [mul_inv_cancel_right₀ hi]⟩
  rw [hrhs] at hmul
  exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < p - 1) (hmul.trans (mul_one (p - 1)).symm)

private lemma sum_planeCard_eq_card {p : ℕ} [NeZero p] (S : Finset (Fin 3 → ZMod p))
    (a : Fin 3 → ZMod p) : ∑ c : ZMod p, planeCard S a c = S.card :=
  (Finset.card_eq_sum_card_fiberwise (f := fun x ↦ dot3 a x) (s := S) (t := Finset.univ)
    (fun _ _ ↦ Finset.mem_univ _)).symm

private lemma sum_pairs_planeCard {p : ℕ} [Fact p.Prime] (S : Finset (Fin 3 → ZMod p)) :
    ∑ a ∈ normNormals3D p, ∑ c : ZMod p, planeCard S a c * (planeCard S a c - 1) / 2 =
      (p + 1) * (S.card * (S.card - 1) / 2) := by
  have hord : (∑ a ∈ normNormals3D p, ∑ c : ZMod p, planeCard S a c * (planeCard S a c - 1)) =
      (p + 1) * (S.card * (S.card - 1)) := by
    calc
      (∑ a ∈ normNormals3D p, ∑ c : ZMod p, planeCard S a c * (planeCard S a c - 1))
        = ∑ a ∈ normNormals3D p, ∑ c : ZMod p,
            (S.offDiag.filter fun xy ↦ dot3 a xy.1 = c ∧ dot3 a xy.2 = c).card :=
          Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun c _ ↦ by
            have hset : (S.offDiag.filter fun xy ↦ dot3 a xy.1 = c ∧ dot3 a xy.2 = c) =
                (S.filter fun x ↦ dot3 a x = c).offDiag := by
              ext ⟨x, y⟩; simp only [Finset.mem_filter, Finset.mem_offDiag]; tauto
            rw [hset, Finset.offDiag_card, mul_self_sub_eq_mul_pred]; rfl
      _ = ∑ a ∈ normNormals3D p,
            (S.offDiag.filter fun xy ↦ dot3 a (xy.2 - xy.1) = 0).card :=
          Finset.sum_congr rfl fun a _ ↦ by
            have hmaps : ∀ xy ∈ S.offDiag.filter (fun xy ↦ dot3 a (xy.2 - xy.1) = 0),
                dot3 a xy.1 ∈ (Finset.univ : Finset (ZMod p)) := fun _ _ ↦ Finset.mem_univ _
            rw [Finset.card_eq_sum_card_fiberwise hmaps]
            refine Finset.sum_congr rfl fun c _ ↦ congr_arg Finset.card ?_
            ext ⟨x, y⟩; simp only [Finset.mem_filter]
            refine ⟨fun ⟨hxy, h1, h2⟩ ↦ ⟨⟨hxy, ?_⟩, h1⟩, fun ⟨⟨hxy, hsub⟩, h1⟩ ↦ ⟨hxy, h1, ?_⟩⟩
            · simp only [dot3, Pi.sub_apply] at h1 h2 ⊢; linear_combination h2 - h1
            · simp only [dot3, Pi.sub_apply] at hsub h1 ⊢; linear_combination hsub + h1
      _ = ∑ xy ∈ S.offDiag,
            ((normNormals3D p).filter fun a ↦ dot3 a (xy.2 - xy.1) = 0).card := by
          simp_rw [Finset.card_filter]; exact Finset.sum_comm
      _ = ∑ _xy ∈ S.offDiag, (p + 1) := Finset.sum_congr rfl fun ⟨x, y⟩ hxy ↦
          card_orth_normNormals3D (sub_ne_zero.mpr (Finset.mem_offDiag.mp hxy).2.2.symm)
      _ = (p + 1) * (S.card * (S.card - 1)) := by
          rw [Finset.sum_const, smul_eq_mul, mul_comm, Finset.offDiag_card,
            mul_self_sub_eq_mul_pred]
  have hlhs : 2 * (∑ a ∈ normNormals3D p, ∑ c : ZMod p,
      planeCard S a c * (planeCard S a c - 1) / 2) =
      ∑ a ∈ normNormals3D p, ∑ c : ZMod p, planeCard S a c * (planeCard S a c - 1) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ Nat.two_mul_div_two_of_even (Nat.even_mul_pred_self _)
  have hrhs : 2 * ((p + 1) * (S.card * (S.card - 1) / 2)) =
      (p + 1) * (S.card * (S.card - 1)) := by
    rw [← mul_assoc, mul_comm 2 (p + 1), mul_assoc,
      Nat.two_mul_div_two_of_even (Nat.even_mul_pred_self _)]
  omega

private lemma planeCard_le_sq_sub_one {p : ℕ} [Fact p.Prime] {S : Finset (Fin 3 → ZMod p)}
    (hS : IsAPFree p (S : Set (Fin 3 → ZMod p))) {a : Fin 3 → ZMod p}
    (ha : a ∈ normNormals3D p) (c : ZMod p) :
    planeCard S a c ≤ (p - 1) ^ 2 := by
  obtain ⟨hH, hdim⟩ := affineHyperplane3D_plane (ne_zero_of_mem_normNormals3D ha) c
  rw [← ncard_affineHyperplane_inter_eq_planeCard, ← maxAPFreeCard_prime_two p]
  exact ncard_inter_affineSubspace_le_maxAPFreeCard hS hH hdim

private lemma exists_pred_secantLine_of_gt {p : ℕ} [Fact p.Prime] (hp : 3 ≤ p)
    {S : Finset (Fin 3 → ZMod p)} (hS : IsAPFree p (S : Set (Fin 3 → ZMod p)))
    {a : Fin 3 → ZMod p} (ha : a ∈ normNormals3D p) {c : ZMod p}
    (hgt : maxAPFreeCard (p - 1) 2 (ZMod p) < planeCard S a c) :
    ∃ L : AffineSubspace (ZMod p) (Fin 3 → ZMod p),
      (L : Set (Fin 3 → ZMod p)).Nonempty ∧ Module.finrank (ZMod p) L.direction = 1 ∧
      L ≤ affineHyperplane a c ∧
      Set.ncard ((L : Set (Fin 3 → ZMod p)) ∩ (S : Set (Fin 3 → ZMod p))) = p - 1 := by
  have : Finite (AffineSubspace (ZMod p) (Fin 3 → ZMod p)) :=
    Finite.of_injective (SetLike.coe : AffineSubspace (ZMod p) (Fin 3 → ZMod p) → Set _)
      AffineSubspace.coe_injective
  obtain ⟨hH, hdim⟩ := affineHyperplane3D_plane (ne_zero_of_mem_normNormals3D ha) c
  obtain ⟨P, hP, hPcard, hlines⟩ := exists_planar_preimage_and_lineCount hS hH hdim
  rw [ncard_affineHyperplane_inter_eq_planeCard] at hPcard
  have hnot : ¬ IsAPFree (p - 1) (P : Set (Fin 2 → ZMod p)) := fun hfree ↦ by
    have hle := hfree.card_le_maxAPFreeCard; omega
  have hex_ac : ∃ ac ∈ lines2D p, secantCard2D P ac = p - 1 := by
    by_contra! hall
    refine hnot (isAPFree_pred_prime_fin_two_of_normNormals hp fun n hn r ↦ ?_)
    have hac : (n, r) ∈ lines2D p := Finset.mem_product.mpr ⟨hn, Finset.mem_univ r⟩
    have hlt := secantCard2D_lt_of_isAPFree hP hac
    have hne := hall (n, r) hac
    change secantCard2D P (n, r) ≤ p - 2; omega
  obtain ⟨ac, hac, hsec⟩ := hex_ac
  have hpos : 0 < lineCount2D P (p - 1) :=
    Finset.card_pos.mpr ⟨ac, Finset.mem_filter.mpr ⟨hac, hsec⟩⟩
  rw [← hlines (p - 1)] at hpos
  obtain ⟨L, hL⟩ := (Set.ncard_pos (Set.toFinite _)).mp hpos
  exact ⟨L, hL.1, hL.2.1, hL.2.2.1, hL.2.2.2⟩

private lemma line_pencil_planes_3D {p : ℕ} [Fact p.Prime]
    {S : Finset (Fin 3 → ZMod p)}
    {L : AffineSubspace (ZMod p) (Fin 3 → ZMod p)}
    (hL : (L : Set (Fin 3 → ZMod p)).Nonempty)
    (hdim : Module.finrank (ZMod p) L.direction = 1)
    (hLsec : Set.ncard ((L : Set (Fin 3 → ZMod p)) ∩ (S : Set (Fin 3 → ZMod p))) = p - 1)
    {F : Finset ((Fin 3 → ZMod p) × ZMod p)}
    (hF_iff : ∀ ac, ac ∈ F ↔ ac ∈ normNormals3D p ×ˢ Finset.univ ∧
      L ≤ affineHyperplane ac.1 ac.2) :
    F.card = p + 1 ∧ ∑ ac ∈ F, planeCard S ac.1 ac.2 = S.card + p * (p - 1) := by
  obtain ⟨x₀, hx₀⟩ := hL
  obtain ⟨v, hv0, hvspan⟩ := (finrank_eq_one_iff' (K := ZMod p) (V := L.direction)).mp hdim
  set d : Fin 3 → ZMod p := v.1
  have hd : d ≠ 0 := fun h0 ↦ hv0 (Subtype.ext h0)
  have hL_range : (L : Set (Fin 3 → ZMod p)) = Set.range (fun t : ZMod p ↦ x₀ + t • d) := by
    ext x; simp only [SetLike.mem_coe, Set.mem_range]
    rw [← AffineSubspace.vsub_right_mem_direction_iff_mem hx₀ x, vsub_eq_sub]
    refine ⟨fun hx ↦ ?_, ?_⟩
    · obtain ⟨t, ht⟩ := hvspan ⟨x - x₀, hx⟩
      exact ⟨t, by rw [show t • d = x - x₀ from congr_arg Subtype.val ht, add_sub_cancel]⟩
    · rintro ⟨t, rfl⟩; simpa [add_sub_cancel_left] using L.direction.smul_mem t v.2
  have hle_iff : ∀ (a : Fin 3 → ZMod p) (c : ZMod p),
      L ≤ affineHyperplane a c ↔ dot3 a d = 0 ∧ dot3 a x₀ = c := by
    intro a c
    change (L : Set (Fin 3 → ZMod p)) ⊆ (affineHyperplane a c : Set _) ↔ _
    rw [hL_range]
    refine ⟨fun hsub ↦ ?_, ?_⟩
    · have h0 : x₀ + (0 : ZMod p) • d ∈ affineHyperplane a c := hsub ⟨0, rfl⟩
      have h1 : x₀ + (1 : ZMod p) • d ∈ affineHyperplane a c := hsub ⟨1, rfl⟩
      simp only [mem_affineHyperplane_iff, Fin.sum_univ_three, zero_smul, add_zero,
        one_smul] at h0 h1
      change dot3 a d = 0 ∧ dot3 a x₀ = c
      refine ⟨?_, h0⟩; simp only [dot3, Pi.add_apply] at h0 h1 ⊢; linear_combination h1 - h0
    · rintro ⟨had, hax₀⟩ _ ⟨t, rfl⟩
      rw [SetLike.mem_coe, mem_affineHyperplane_iff, Fin.sum_univ_three]
      simp only [dot3] at had hax₀
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; linear_combination hax₀ + t * had
  set PL := (normNormals3D p).filter fun a ↦ dot3 a d = 0
  have hbij_F : F = PL.image (fun a ↦ (a, dot3 a x₀)) := by
    ext ⟨a, c⟩; rw [hF_iff]
    simp only [PL, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, and_true,
      Finset.mem_image, hle_iff, Prod.mk.injEq]
    exact ⟨fun ⟨ha, had, hc⟩ ↦ ⟨a, ⟨ha, had⟩, rfl, hc⟩,
      fun ⟨a', ⟨ha', had'⟩, ha_eq, hc_eq⟩ ↦ by subst ha_eq hc_eq; exact ⟨ha', had', rfl⟩⟩
  have hPL_inj : Function.Injective (fun a : Fin 3 → ZMod p ↦ (a, dot3 a x₀)) :=
    fun _ _ h ↦ congr_arg Prod.fst h
  refine ⟨by rw [hbij_F, Finset.card_image_of_injective _ hPL_inj,
    card_orth_normNormals3D hd], ?_⟩
  rw [hbij_F, Finset.sum_image (fun _ _ _ _ h ↦ hPL_inj h)]
  have hsum_pts : (∑ a ∈ PL, planeCard S a (dot3 a x₀)) =
      ∑ x ∈ S, (PL.filter fun a ↦ dot3 a (x - x₀) = 0).card := by
    calc
      (∑ a ∈ PL, planeCard S a (dot3 a x₀))
        = ∑ a ∈ PL, ∑ x ∈ S, if dot3 a x = dot3 a x₀ then 1 else 0 :=
          Finset.sum_congr rfl fun a _ ↦ by rw [planeCard, Finset.card_filter]
      _ = ∑ x ∈ S, ∑ a ∈ PL, if dot3 a x = dot3 a x₀ then 1 else 0 := Finset.sum_comm
      _ = ∑ x ∈ S, (PL.filter fun a ↦ dot3 a (x - x₀) = 0).card := by
          refine Finset.sum_congr rfl fun x _ ↦ ?_; rw [Finset.card_filter]
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          have hiff : (dot3 a x = dot3 a x₀) ↔ (dot3 a (x - x₀) = 0) := by
            simp only [dot3, Pi.sub_apply]
            exact ⟨fun h ↦ by linear_combination h, fun h ↦ by linear_combination h⟩
          simp [hiff]
  rw [hsum_pts]
  classical
  let SL := S.filter (· ∈ L)
  let SR := S.filter (· ∉ L)
  have hSL_card : SL.card = p - 1 := by
    have hset : ((L : Set (Fin 3 → ZMod p)) ∩ (S : Set _)) = (SL : Set _) := by
      ext x; simp [SL, and_comm]
    rw [← Set.ncard_coe_finset, ← hset, hLsec]
  have hpart : SL ∪ SR = S ∧ Disjoint SL SR :=
    ⟨Finset.filter_union_filter_not_eq _ S, Finset.disjoint_filter_filter_not S S _⟩
  have hSR_card : SR.card = S.card - (p - 1) := by
    have hadd := Finset.card_union_of_disjoint hpart.2; rw [hpart.1, hSL_card] at hadd; omega
  have hsum_SL : (∑ x ∈ SL, (PL.filter fun a ↦ dot3 a (x - x₀) = 0).card) =
      (p + 1) * (p - 1) := by
    have hc : ∀ x ∈ SL, (PL.filter fun a ↦ dot3 a (x - x₀) = 0).card = p + 1 := fun x hx ↦ by
      have hxL : x ∈ (L : Set (Fin 3 → ZMod p)) := (Finset.mem_filter.mp hx).2
      rw [hL_range] at hxL; obtain ⟨t, rfl⟩ := hxL
      have hfilt : (PL.filter fun a ↦ dot3 a (x₀ + t • d - x₀) = 0) = PL :=
        Finset.filter_true_of_mem fun a ha ↦ by
          have had : dot3 a d = 0 := (Finset.mem_filter.mp ha).2
          simp only [dot3] at had ⊢
          simp only [add_sub_cancel_left, Pi.smul_apply, smul_eq_mul]; linear_combination t * had
      rw [hfilt, card_orth_normNormals3D hd]
    rw [Finset.sum_congr rfl hc, Finset.sum_const, smul_eq_mul, hSL_card, mul_comm]
  have hsum_SR : (∑ x ∈ SR, (PL.filter fun a ↦ dot3 a (x - x₀) = 0).card) =
      S.card - (p - 1) := by
    have hc : ∀ x ∈ SR, (PL.filter fun a ↦ dot3 a (x - x₀) = 0).card = 1 := fun x hx ↦ by
      have hxnot : x ∉ (L : Set _) := (Finset.mem_filter.mp hx).2
      have hw : ∀ t : ZMod p, x - x₀ ≠ t • d := fun t ht ↦ hxnot (by
        rw [hL_range]; exact ⟨t, by change x₀ + t • d = x; rw [← ht, add_sub_cancel]⟩)
      have hfilt : (PL.filter fun a ↦ dot3 a (x - x₀) = 0) =
          (normNormals3D p).filter (fun a ↦ dot3 a d = 0 ∧ dot3 a (x - x₀) = 0) := by
        ext a; simp [PL, and_assoc]
      rw [hfilt, card_orth_two_normNormals3D hd hw]
    rw [Finset.sum_congr rfl hc, Finset.sum_const, smul_eq_mul, mul_one, hSR_card]
  have hle_S : p - 1 ≤ S.card := hSL_card ▸ Finset.card_le_card (Finset.filter_subset _ S)
  nth_rw 1 [← hpart.1]
  rw [Finset.sum_union hpart.2, hsum_SL, hsum_SR, add_mul, one_mul]
  omega

private lemma three_dim_plane_line_setup {p : ℕ} [Fact p.Prime] (hp : 3 ≤ p)
    {S : Finset (Fin 3 → ZMod p)} (hS : IsAPFree p (S : Set (Fin 3 → ZMod p))) :
    ∃ inc : ℕ → ℕ,
      (∀ a ∈ normNormals3D p, ∀ c : ZMod p,
        planeCard S a c ≤ (p - 1) ^ 2 ∧
        S.card - (p - 1) * (p - 1) ^ 2 ≤ planeCard S a c ∧
        (planeCard S a c ≤ maxAPFreeCard (p - 1) 2 (ZMod p) ∨
          (S.card + p * (p - 1)) - p * (p - 1) ^ 2 ≤ planeCard S a c)) ∧
      (∀ W : Finset ℕ,
        (∀ k, (S.card + p * (p - 1)) - p * (p - 1) ^ 2 ≤ k → k ≤ (p - 1) ^ 2 → k ∈ W) →
        ∀ w : ℕ → ℤ,
          (∀ f : ℕ → ℕ, (∑ m ∈ W, f m) = p + 1 →
            (∑ m ∈ W, m * f m) = S.card + p * (p - 1) →
            (∑ m ∈ W, w m * (f m : ℤ)) = 0) →
          (∑ m ∈ W, w m * (inc m : ℤ)) = 0) ∧
      (∀ m b : ℕ,
        (∀ H : AffineSubspace (ZMod p) (Fin 3 → ZMod p),
          (H : Set (Fin 3 → ZMod p)).Nonempty → Module.finrank (ZMod p) H.direction = 2 →
          Set.ncard ((H : Set (Fin 3 → ZMod p)) ∩ (S : Set (Fin 3 → ZMod p))) = m →
          b ≤ Set.ncard {L : AffineSubspace (ZMod p) (Fin 3 → ZMod p) |
            (L : Set (Fin 3 → ZMod p)).Nonempty ∧ Module.finrank (ZMod p) L.direction = 1 ∧
            L ≤ H ∧ Set.ncard ((L : Set (Fin 3 → ZMod p)) ∩ (S : Set _)) = p - 1}) →
        b * (∑ a ∈ normNormals3D p, (Finset.univ.filter fun c : ZMod p ↦
          planeCard S a c = m).card) ≤ inc m) ∧
      (∀ m b : ℕ,
        (∀ H : AffineSubspace (ZMod p) (Fin 3 → ZMod p),
          (H : Set (Fin 3 → ZMod p)).Nonempty → Module.finrank (ZMod p) H.direction = 2 →
          Set.ncard ((H : Set (Fin 3 → ZMod p)) ∩ (S : Set (Fin 3 → ZMod p))) = m →
          Set.ncard {L : AffineSubspace (ZMod p) (Fin 3 → ZMod p) |
            (L : Set (Fin 3 → ZMod p)).Nonempty ∧ Module.finrank (ZMod p) L.direction = 1 ∧
            L ≤ H ∧ Set.ncard ((L : Set (Fin 3 → ZMod p)) ∩ (S : Set _)) = p - 1} ≤ b) →
        inc m ≤ b * (∑ a ∈ normNormals3D p, (Finset.univ.filter fun c : ZMod p ↦
          planeCard S a c = m).card)) := by
  classical
  have : Finite (AffineSubspace (ZMod p) (Fin 3 → ZMod p)) :=
    Finite.of_injective (SetLike.coe : AffineSubspace (ZMod p) (Fin 3 → ZMod p) → Set _)
      AffineSubspace.coe_injective
  set Pall := normNormals3D p ×ˢ (Finset.univ : Finset (ZMod p))
  set Lset : Set (AffineSubspace (ZMod p) (Fin 3 → ZMod p)) :=
    {L | (L : Set (Fin 3 → ZMod p)).Nonempty ∧ Module.finrank (ZMod p) L.direction = 1 ∧
      Set.ncard ((L : Set (Fin 3 → ZMod p)) ∩ (S : Set (Fin 3 → ZMod p))) = p - 1}
  have hLset_fin : Lset.Finite := Set.toFinite Lset
  set LF := hLset_fin.toFinset
  let inc (m : ℕ) : ℕ :=
    ((LF ×ˢ (Pall.filter fun ac ↦ planeCard S ac.1 ac.2 = m)).filter
      fun lac ↦ lac.1 ≤ affineHyperplane lac.2.1 lac.2.2).card
  have hpencil_ge : ∀ L : AffineSubspace (ZMod p) (Fin 3 → ZMod p),
      (L : Set (Fin 3 → ZMod p)).Nonempty → Module.finrank (ZMod p) L.direction = 1 →
      Set.ncard ((L : Set (Fin 3 → ZMod p)) ∩ (S : Set (Fin 3 → ZMod p))) = p - 1 →
      ∀ a ∈ normNormals3D p, ∀ c : ZMod p, L ≤ affineHyperplane a c →
        (S.card + p * (p - 1)) - p * (p - 1) ^ 2 ≤ planeCard S a c := by
    intro L hL hdim hLsec a ha c hLH
    set FL := Pall.filter fun ac ↦ L ≤ affineHyperplane ac.1 ac.2
    obtain ⟨hFcard, hFsum⟩ := line_pencil_planes_3D hL hdim hLsec (F := FL)
      (fun ac ↦ Finset.mem_filter)
    have hmemF : (a, c) ∈ FL := Finset.mem_filter.mpr
      ⟨Finset.mem_product.mpr ⟨ha, Finset.mem_univ c⟩, hLH⟩
    have her_sum := Finset.add_sum_erase FL (fun ac ↦ planeCard S ac.1 ac.2) hmemF
    dsimp only at her_sum; rw [hFsum] at her_sum
    have her_le : (∑ ac ∈ FL.erase (a, c), planeCard S ac.1 ac.2) ≤
        ∑ _ac ∈ FL.erase (a, c), (p - 1) ^ 2 := Finset.sum_le_sum fun ac hac ↦
      planeCard_le_sq_sub_one hS (Finset.mem_product.mp (Finset.mem_filter.mp
        (Finset.mem_erase.mp hac).2).1).1 ac.2
    rw [Finset.sum_const, smul_eq_mul, Finset.card_erase_of_mem hmemF, hFcard,
      Nat.add_sub_cancel] at her_le; omega
  have hinc_plane_eq : ∀ m : ℕ, inc m = ∑ ac ∈ Pall.filter (fun ac ↦ planeCard S ac.1 ac.2 = m),
      Set.ncard {L : AffineSubspace (ZMod p) (Fin 3 → ZMod p) |
        (L : Set (Fin 3 → ZMod p)).Nonempty ∧ Module.finrank (ZMod p) L.direction = 1 ∧
        L ≤ affineHyperplane ac.1 ac.2 ∧
        Set.ncard ((L : Set (Fin 3 → ZMod p)) ∩ (S : Set (Fin 3 → ZMod p))) = p - 1} := fun m ↦ by
    have hcomm : inc m = ∑ ac ∈ Pall.filter (fun ac ↦ planeCard S ac.1 ac.2 = m),
        (LF.filter fun L ↦ L ≤ affineHyperplane ac.1 ac.2).card := by
      simp only [inc, Finset.card_filter, Finset.sum_product]; exact Finset.sum_comm
    rw [hcomm]; refine Finset.sum_congr rfl fun ac _ ↦ ?_
    have hset : ((LF.filter fun L ↦ L ≤ affineHyperplane ac.1 ac.2 : Finset _) :
        Set (AffineSubspace (ZMod p) (Fin 3 → ZMod p))) =
        {L : AffineSubspace (ZMod p) (Fin 3 → ZMod p) |
          (L : Set (Fin 3 → ZMod p)).Nonempty ∧ Module.finrank (ZMod p) L.direction = 1 ∧
          L ≤ affineHyperplane ac.1 ac.2 ∧
          Set.ncard ((L : Set (Fin 3 → ZMod p)) ∩ (S : Set (Fin 3 → ZMod p))) = p - 1} := by
      ext L; simp only [Finset.mem_coe, Finset.mem_filter, Set.Finite.mem_toFinset, Lset, LF,
        Set.mem_ofPred]; tauto
    rw [← Set.ncard_coe_finset, hset]
  have hcnt_eq : ∀ m : ℕ, (Pall.filter fun ac ↦ planeCard S ac.1 ac.2 = m).card =
      ∑ a ∈ normNormals3D p, (Finset.univ.filter fun c : ZMod p ↦ planeCard S a c = m).card :=
    fun m ↦ by simp only [Pall, Finset.card_filter, Finset.sum_product]
  refine ⟨inc, ?_, ?_, ?_, ?_⟩
  · intro a ha c; refine ⟨planeCard_le_sq_sub_one hS ha c, ?_, ?_⟩
    · have hsum := sum_planeCard_eq_card S a
      have her := Finset.add_sum_erase Finset.univ (fun r ↦ planeCard S a r) (Finset.mem_univ c)
      have hle : (∑ r ∈ Finset.univ.erase c, planeCard S a r) ≤
          ∑ _r ∈ Finset.univ.erase c, (p - 1) ^ 2 :=
        Finset.sum_le_sum fun r _ ↦ planeCard_le_sq_sub_one hS ha r
      rw [Finset.sum_const, smul_eq_mul, Finset.card_erase_of_mem (Finset.mem_univ c),
        Finset.card_univ, ZMod.card] at hle; omega
    · by_cases hle : planeCard S a c ≤ maxAPFreeCard (p - 1) 2 (ZMod p)
      · exact Or.inl hle
      · obtain ⟨L, hL, hdim, hLH, hLsec⟩ :=
          exists_pred_secantLine_of_gt hp hS ha (Nat.lt_of_not_ge hle)
        exact Or.inr (hpencil_ge L hL hdim hLsec a ha c hLH)
  · intro W hW_mem w hw
    have hl : ∀ m, inc m = ∑ L ∈ LF, ((Pall.filter fun ac ↦ L ≤
        affineHyperplane ac.1 ac.2).filter
          fun ac ↦ planeCard S ac.1 ac.2 = m).card := fun m ↦ by
      simp only [inc, Finset.card_filter, Finset.sum_product]
      refine Finset.sum_congr rfl fun L _ ↦ ?_; simp only [Finset.sum_filter]
      exact Finset.sum_congr rfl fun ac _ ↦ by split_ifs <;> simp_all
    simp_rw [hl, Nat.cast_sum, Finset.mul_sum]; rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun L hLF ↦ ?_
    obtain ⟨hL, hdim, hLsec⟩ := hLset_fin.mem_toFinset.mp hLF
    set FL := Pall.filter fun ac ↦ L ≤ affineHyperplane ac.1 ac.2
    obtain ⟨hFcard, hFsum⟩ := line_pencil_planes_3D hL hdim hLsec (F := FL)
      (fun ac ↦ Finset.mem_filter)
    have hmaps_FL : ∀ ac ∈ FL, planeCard S ac.1 ac.2 ∈ W := fun ac hac ↦ by
      obtain ⟨hacP, hLH⟩ := Finset.mem_filter.mp hac
      have ha : ac.1 ∈ normNormals3D p := (Finset.mem_product.mp hacP).1
      exact hW_mem _ (hpencil_ge L hL hdim hLsec ac.1 ha ac.2 hLH)
        (planeCard_le_sq_sub_one hS ha ac.2)
    let f (m : ℕ) : ℕ := (FL.filter fun ac ↦ planeCard S ac.1 ac.2 = m).card
    have hc1 : (∑ m ∈ W, f m) = p + 1 :=
      (Finset.card_eq_sum_card_fiberwise hmaps_FL).symm.trans hFcard
    have hc2 : (∑ m ∈ W, m * f m) = S.card + p * (p - 1) := by
      rw [← hFsum, ← Finset.sum_fiberwise_of_maps_to hmaps_FL]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [Finset.sum_congr rfl (fun _ hac ↦ (Finset.mem_filter.mp hac).2),
        Finset.sum_const, smul_eq_mul, mul_comm]
    exact hw f hc1 hc2
  · intro m b hb; rw [← hcnt_eq m, hinc_plane_eq m]
    simpa [mul_comm] using Finset.sum_le_sum (s := Pall.filter fun ac ↦ planeCard S ac.1 ac.2 = m)
      (f := fun _ ↦ b) fun ac hac ↦ by
        obtain ⟨hacP, hm⟩ := Finset.mem_filter.mp hac
        obtain ⟨hH, hdim⟩ := affineHyperplane3D_plane
          (ne_zero_of_mem_normNormals3D (Finset.mem_product.mp hacP).1) ac.2
        exact hb _ hH hdim ((ncard_affineHyperplane_inter_eq_planeCard S ac.1 ac.2).trans hm)
  · intro m b hb; rw [← hcnt_eq m, hinc_plane_eq m]
    simpa [mul_comm] using Finset.sum_le_sum (s := Pall.filter fun ac ↦ planeCard S ac.1 ac.2 = m)
      (g := fun _ ↦ b) fun ac hac ↦ by
        obtain ⟨hacP, hm⟩ := Finset.mem_filter.mp hac
        obtain ⟨hH, hdim⟩ := affineHyperplane3D_plane
          (ne_zero_of_mem_normNormals3D (Finset.mem_product.mp hacP).1) ac.2
        exact hb _ hH hdim ((ncard_affineHyperplane_inter_eq_planeCard S ac.1 ac.2).trans hm)

private lemma fiberwise_plane_sums {p : ℕ} [Fact p.Prime]
    (S : Finset (Fin 3 → ZMod p)) (V : Finset ℕ) {a : Fin 3 → ZMod p}
    (hmem : ∀ c : ZMod p, planeCard S a c ∈ V) :
    (∑ m ∈ V, (Finset.univ.filter fun c : ZMod p ↦ planeCard S a c = m).card) = p ∧
    (∑ m ∈ V, m * (Finset.univ.filter fun c : ZMod p ↦ planeCard S a c = m).card) = S.card ∧
    (∑ c : ZMod p, planeCard S a c * (planeCard S a c - 1) / 2) =
      ∑ m ∈ V, (m * (m - 1) / 2) *
        (Finset.univ.filter fun c : ZMod p ↦ planeCard S a c = m).card := by
  have hmaps : ∀ c ∈ (Finset.univ : Finset (ZMod p)), planeCard S a c ∈ V := fun c _ ↦ hmem c
  refine ⟨by simpa using (Finset.card_eq_sum_card_fiberwise hmaps).symm, ?_, ?_⟩
  · rw [← sum_planeCard_eq_card S a, ← Finset.sum_fiberwise_of_maps_to hmaps]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [Finset.sum_congr rfl (fun _ hc ↦ (Finset.mem_filter.mp hc).2),
      Finset.sum_const, smul_eq_mul, mul_comm]
  · rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [Finset.sum_congr rfl (fun c hc ↦ by rw [(Finset.mem_filter.mp hc).2]),
      Finset.sum_const, smul_eq_mul, mul_comm]

/-- **Theorem 1.5**: in $\mathbb{F}_5^3$, every $5$-progression-free subset has size strictly less
than $74$, i.e., $r_5(\mathbb{F}_5^3) < 74$. -/
theorem maxAPFreeCard_five_three_lt : maxAPFreeCard 5 3 (ZMod 5) < 74 := by
  obtain ⟨S₀, hS₀, hmax⟩ := maxAPFreeCard_spec (k := 5) (by decide) 3 (ZMod 5)
  rw [← hmax]; by_contra! hge
  obtain ⟨S, hsub, hScard⟩ := Finset.exists_subset_card_eq (s := S₀) (n := 74) hge
  have hS : IsAPFree 5 (S : Set (Fin 3 → ZMod 5)) := hS₀.anti (Finset.coe_subset.mpr hsub)
  obtain ⟨inc, hbounds, hrel, hge_inc, hle_inc⟩ := three_dim_plane_line_setup (by decide) hS
  let cnt (a : Fin 3 → ZMod 5) (m : ℕ) : ℕ :=
    (Finset.univ.filter fun c : ZMod 5 ↦ planeCard S a c = m).card
  have hinc_eq : (inc 16 : ℤ) - 2 * (inc 15 : ℤ) - 5 * (inc 14 : ℤ) = 0 := by
    have h0 := hrel {14, 15, 16} (fun k hk1 hk2 ↦ by rw [hScard] at hk1; simp; omega)
      (fun m ↦ if m = 16 then 1 else if m = 15 then -2 else -5)
      (fun f hf1 hf2 ↦ by rw [hScard] at hf2; norm_num at hf1 hf2 ⊢; omega)
    norm_num at h0; linarith
  have hA := hge_inc 16 12 fun _ hH hdim hc ↦ plane_sixteen_fourLines_ge_twelve hS hH hdim hc
  have hB := hle_inc 15 15 fun _ hH hdim hc ↦
    plane_fourteen_fifteen_fourLines_le hS hH hdim (by simp) hc
  have hC := hle_inc 14 14 fun _ hH hdim hc ↦
    plane_fourteen_fifteen_fourLines_le hS hH hdim (by simp) hc
  have hsum_cls : ∀ a ∈ normNormals3D 5,
      (6 : ℤ) ≤ 3 * (12 * (cnt a 16 : ℤ) - 30 * (cnt a 15 : ℤ) - 70 * (cnt a 14 : ℤ)) -
        2 * (31 * (∑ c : ZMod 5, (planeCard S a c * (planeCard S a c - 1) / 2) : ℕ) -
          16206) := by
    intro a ha
    have hmem : ∀ c : ZMod 5, planeCard S a c ∈ ({10, 11, 14, 15, 16} : Finset ℕ) := fun c ↦ by
      obtain ⟨h1, h2, h3⟩ := hbounds a ha c
      rw [hScard] at h2 h3; rw [show 5 - 1 = 4 from rfl, maxAPFreeCard_four_five_two] at h3
      simp; omega
    obtain ⟨hc1, hc2, hc3⟩ := fiberwise_plane_sums S {10, 11, 14, 15, 16} hmem
    rw [hScard] at hc2
    change (∑ m ∈ ({10, 11, 14, 15, 16} : Finset ℕ), cnt a m) = 5 at hc1
    change (∑ m ∈ ({10, 11, 14, 15, 16} : Finset ℕ), m * cnt a m) = 74 at hc2
    change (∑ c : ZMod 5, planeCard S a c * (planeCard S a c - 1) / 2) =
      ∑ m ∈ ({10, 11, 14, 15, 16} : Finset ℕ), (m * (m - 1) / 2) * cnt a m at hc3
    norm_num at hc1 hc2 hc3; rw [hc3]; push_cast; omega
  have hpairs := sum_pairs_planeCard S; rw [hScard] at hpairs
  have hpos_sum : (31 * 6 : ℤ) ≤ ∑ a ∈ normNormals3D 5,
      (3 * (12 * (cnt a 16 : ℤ) - 30 * (cnt a 15 : ℤ) - 70 * (cnt a 14 : ℤ)) -
        2 * (31 * (∑ c : ZMod 5, (planeCard S a c * (planeCard S a c - 1) / 2) : ℕ) -
          16206)) := by
    simpa [card_normNormals3D] using Finset.sum_le_sum hsum_cls
  simp only [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, card_normNormals3D,
    nsmul_eq_mul, ← Nat.cast_sum, hpairs] at hpos_sum
  change 12 * (∑ a ∈ normNormals3D 5, cnt a 16) ≤ inc 16 at hA
  change inc 15 ≤ 15 * (∑ a ∈ normNormals3D 5, cnt a 15) at hB
  change inc 14 ≤ 14 * (∑ a ∈ normNormals3D 5, cnt a 14) at hC
  omega

/-- **Theorem 1.6**: in $\mathbb{F}_7^3$, every $7$-progression-free subset has size strictly less
than $243$, i.e., $r_7(\mathbb{F}_7^3) < 243$. -/
theorem maxAPFreeCard_seven_three_lt : maxAPFreeCard 7 3 (ZMod 7) < 243 := by
  obtain ⟨S₀, hS₀, hmax⟩ := maxAPFreeCard_spec (k := 7) (by decide) 3 (ZMod 7)
  rw [← hmax]; by_contra! hge
  obtain ⟨S, hsub, hScard⟩ := Finset.exists_subset_card_eq (s := S₀) (n := 243) hge
  have hS : IsAPFree 7 (S : Set (Fin 3 → ZMod 7)) := hS₀.anti (Finset.coe_subset.mpr hsub)
  obtain ⟨inc, hbounds, hrel, hge_inc, hle_inc⟩ := three_dim_plane_line_setup (by decide) hS
  let cnt (a : Fin 3 → ZMod 7) (m : ℕ) : ℕ :=
    (Finset.univ.filter fun c : ZMod 7 ↦ planeCard S a c = m).card
  have hinc_eq : 3 * (inc 36 : ℤ) - 5 * (inc 35 : ℤ) - 13 * (inc 34 : ℤ) -
      21 * (inc 33 : ℤ) = 0 := by
    have h0 := hrel {33, 34, 35, 36} (fun k hk1 hk2 ↦ by rw [hScard] at hk1; simp; omega)
      (fun m ↦ if m = 36 then 3 else if m = 35 then -5 else if m = 34 then -13 else -21)
      (fun f hf1 hf2 ↦ by rw [hScard] at hf2; norm_num at hf1 hf2 ⊢; omega)
    norm_num at h0; linarith
  have h36 := hge_inc 36 18 fun _ hH hdim hc ↦ (plane_seven_sixLines_bounds hS hH hdim).1 hc
  have h35 := hle_inc 35 33 fun _ hH hdim hc ↦ (plane_seven_sixLines_bounds hS hH hdim).2.1 hc
  have h34 := hle_inc 34 30 fun _ hH hdim hc ↦ (plane_seven_sixLines_bounds hS hH hdim).2.2.1 hc
  have h33 := hle_inc 33 28 fun _ hH hdim hc ↦
    (plane_seven_sixLines_bounds hS hH hdim).2.2.2.1 hc
  have hsum_cls : ∀ a ∈ normNormals3D 7,
      (81 : ℤ) ≤ 4 * (54 * (cnt a 36 : ℤ) - 165 * (cnt a 35 : ℤ) -
        390 * (cnt a 34 : ℤ) - 588 * (cnt a 33 : ℤ)) -
        5 * (57 * (∑ c : ZMod 7, (planeCard S a c * (planeCard S a c - 1) / 2) : ℕ) -
          235224) := by
    intro a ha
    have hmem : ∀ c : ZMod 7, planeCard S a c ∈ ({27, 28, 29, 33, 34, 35, 36} : Finset ℕ) :=
      fun c ↦ by
        obtain ⟨h1, h2, h3⟩ := hbounds a ha c
        rw [hScard] at h2 h3; rw [show 7 - 1 = 6 from rfl, maxAPFreeCard_six_seven_two] at h3
        simp; omega
    obtain ⟨hc1, hc2, hc3⟩ := fiberwise_plane_sums S {27, 28, 29, 33, 34, 35, 36} hmem
    rw [hScard] at hc2
    change (∑ m ∈ ({27, 28, 29, 33, 34, 35, 36} : Finset ℕ), cnt a m) = 7 at hc1
    change (∑ m ∈ ({27, 28, 29, 33, 34, 35, 36} : Finset ℕ), m * cnt a m) = 243 at hc2
    change (∑ c : ZMod 7, planeCard S a c * (planeCard S a c - 1) / 2) =
      ∑ m ∈ ({27, 28, 29, 33, 34, 35, 36} : Finset ℕ), (m * (m - 1) / 2) * cnt a m at hc3
    norm_num at hc1 hc2 hc3; rw [hc3]; push_cast; omega
  have hpairs := sum_pairs_planeCard S; rw [hScard] at hpairs
  have hpos_sum : (57 * 81 : ℤ) ≤ ∑ a ∈ normNormals3D 7,
      (4 * (54 * (cnt a 36 : ℤ) - 165 * (cnt a 35 : ℤ) -
        390 * (cnt a 34 : ℤ) - 588 * (cnt a 33 : ℤ)) -
        5 * (57 * (∑ c : ZMod 7, (planeCard S a c * (planeCard S a c - 1) / 2) : ℕ) -
          235224)) := by
    simpa [card_normNormals3D] using Finset.sum_le_sum hsum_cls
  simp only [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, card_normNormals3D,
    nsmul_eq_mul, ← Nat.cast_sum, hpairs] at hpos_sum
  change 18 * (∑ a ∈ normNormals3D 7, cnt a 36) ≤ inc 36 at h36
  change inc 35 ≤ 33 * (∑ a ∈ normNormals3D 7, cnt a 35) at h35
  change inc 34 ≤ 30 * (∑ a ∈ normNormals3D 7, cnt a 34) at h34
  change inc 33 ≤ 28 * (∑ a ∈ normNormals3D 7, cnt a 33) at h33
  omega

/-! ### Explicit $70$-Point Line-Free Set in $\mathbb{F}_5^3$ and $\alpha_5 \ge 4.121$ -/

private def inFig70 (x0 x1 x2 : ZMod 5) : Bool :=
  if x0 = 0 then
    decide ((x1, x2) ∈ ([(3, 1), (1, 3), (3, 2), (2, 3), (2, 4), (4, 2)] :
      List (ZMod 5 × ZMod 5)))
  else if x0 = 1 ∨ x0 = 4 then
    decide ((x1, x2) ∈ ([(0, 1), (1, 0), (1, 2), (1, 3), (1, 4), (2, 1), (2, 2), (2, 3),
      (2, 4), (3, 1), (3, 2), (3, 4), (4, 1), (4, 2), (4, 3), (4, 4)] : List (ZMod 5 × ZMod 5)))
  else if x0 = 2 then
    decide ((x1, x2) ∈ ([(0, 3), (0, 4), (1, 1), (1, 2), (1, 4), (2, 1), (2, 2), (2, 3),
      (2, 4), (3, 0), (3, 1), (3, 3), (3, 4), (4, 0), (4, 1), (4, 3)] : List (ZMod 5 × ZMod 5)))
  else
    decide ((x1, x2) ∈ ([(0, 3), (0, 4), (1, 1), (1, 2), (1, 3), (1, 4), (2, 1), (2, 2),
      (3, 0), (3, 2), (3, 3), (3, 4), (4, 0), (4, 1), (4, 2), (4, 3)] : List (ZMod 5 × ZMod 5)))

/-- Explicit $70$-point line-free subset of $\mathbb{F}_5^3$ (Figure 4 of the paper, layered along
coordinate `0`). -/
def fig70Set : Finset (Fin 3 → ZMod 5) :=
  (Finset.univ.filter fun t : ZMod 5 × ZMod 5 × ZMod 5 ↦ inFig70 t.1 t.2.1 t.2.2 = true).map
    ⟨fun t ↦ ![t.1, t.2.1, t.2.2], fun t₁ t₂ h ↦ by
      ext <;> [exact congr_fun h 0; exact congr_fun h 1; exact congr_fun h 2]⟩

private lemma mem_fig70Set_iff_inFig70 {x : Fin 3 → ZMod 5} :
    x ∈ fig70Set ↔ inFig70 (x 0) (x 1) (x 2) = true := by
  simp only [fig70Set, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and]
  refine ⟨?_, fun hx ↦ ⟨(x 0, x 1, x 2), hx, by ext i; fin_cases i <;> rfl⟩⟩
  rintro ⟨t, ht, rfl⟩; exact ht

/-- Membership characterization for `fig70Set` in coordinates `(x 0, x 1, x 2)`. -/
@[simp, grind =]
theorem mem_fig70Set_iff {x : Fin 3 → ZMod 5} :
    x ∈ fig70Set ↔
      if x 0 = 0 then
        (x 1, x 2) ∈ ([(3, 1), (1, 3), (3, 2), (2, 3), (2, 4), (4, 2)] :
          List (ZMod 5 × ZMod 5))
      else if x 0 = 1 ∨ x 0 = 4 then
        (x 1, x 2) ∈ ([(0, 1), (1, 0), (1, 2), (1, 3), (1, 4), (2, 1), (2, 2), (2, 3),
          (2, 4), (3, 1), (3, 2), (3, 4), (4, 1), (4, 2), (4, 3), (4, 4)] :
          List (ZMod 5 × ZMod 5))
      else if x 0 = 2 then
        (x 1, x 2) ∈ ([(0, 3), (0, 4), (1, 1), (1, 2), (1, 4), (2, 1), (2, 2), (2, 3),
          (2, 4), (3, 0), (3, 1), (3, 3), (3, 4), (4, 0), (4, 1), (4, 3)] :
          List (ZMod 5 × ZMod 5))
      else
        (x 1, x 2) ∈ ([(0, 3), (0, 4), (1, 1), (1, 2), (1, 3), (1, 4), (2, 1), (2, 2),
          (3, 0), (3, 2), (3, 3), (3, 4), (4, 0), (4, 1), (4, 2), (4, 3)] :
          List (ZMod 5 × ZMod 5)) := by
  rw [mem_fig70Set_iff_inFig70]
  dsimp only [inFig70]
  split_ifs <;> exact decide_eq_true_iff

/-- The explicit configuration `fig70Set` has cardinality $70$. -/
theorem card_fig70Set : fig70Set.card = 70 := by
  rw [fig70Set, Finset.card_map]
  decide

private lemma line_misses_fig70_of_norm (a d : Fin 3 → ZMod 5)
    (hd : d ∈ normNormals3D 5) :
    (d 0 = 1 → a 0 = 0 → ∃ t : ZMod 5, a + t • d ∉ fig70Set) ∧
    (d 0 = 0 → d 1 = 1 → a 1 = 0 → ∃ t : ZMod 5, a + t • d ∉ fig70Set) ∧
    (d 0 = 0 → d 1 = 0 → d 2 = 1 → a 2 = 0 → ∃ t : ZMod 5, a + t • d ∉ fig70Set) := by
  have h10 : ∀ b1 : Fin 5, ∀ a1 a2 b2 : ZMod 5,
      ∃ t : ZMod 5, inFig70 t (a1 + t * (b1.val : ZMod 5)) (a2 + t * b2) = false := by
    intro b1; fin_cases b1 <;> decide
  have h01 : ∀ a0 a2 b2 : ZMod 5, ∃ t : ZMod 5, inFig70 a0 t (a2 + t * b2) = false := by decide
  have h00 : ∀ a0 a1 : ZMod 5, ∃ t : ZMod 5, inFig70 a0 a1 t = false := by decide
  have h01_ne : (0 : ZMod 5) ≠ 1 := by decide
  rcases mem_normNormals3D_iff.mp hd with rfl | ⟨c, rfl⟩ | ⟨b1, b2, rfl⟩
  · refine ⟨fun h _ ↦ absurd h h01_ne, fun _ h _ ↦ absurd h h01_ne, fun _ _ _ ha2 ↦ ?_⟩
    obtain ⟨t, ht⟩ := h00 (a 0) (a 1)
    refine ⟨t, fun hmem ↦ ?_⟩
    have hmem' := mem_fig70Set_iff_inFig70.mp hmem
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, mul_zero, add_zero, ha2, zero_add, mul_one] at hmem'
    rw [ht] at hmem'; exact Bool.false_ne_true hmem'
  · refine ⟨fun h _ ↦ absurd h h01_ne, fun _ _ ha1 ↦ ?_, fun _ h _ _ ↦ absurd h.symm h01_ne⟩
    obtain ⟨t, ht⟩ := h01 (a 0) (a 2) c
    refine ⟨t, fun hmem ↦ ?_⟩
    have hmem' := mem_fig70Set_iff_inFig70.mp hmem
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, mul_zero, add_zero, ha1, zero_add, mul_one] at hmem'
    rw [ht] at hmem'; exact Bool.false_ne_true hmem'
  · refine ⟨fun _ ha0 ↦ ?_, fun h _ _ ↦ absurd h.symm h01_ne,
      fun h _ _ _ ↦ absurd h.symm h01_ne⟩
    obtain ⟨t, ht⟩ := h10 ⟨b1.val, b1.val_lt⟩ (a 1) (a 2) b2
    refine ⟨t, fun hmem ↦ ?_⟩
    have hmem' := mem_fig70Set_iff_inFig70.mp hmem
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, mul_one, ha0, zero_add] at hmem'
    dsimp only at ht; rw [ZMod.natCast_zmod_val] at ht
    rw [ht] at hmem'; exact Bool.false_ne_true hmem'

/-- The $70$-point configuration `fig70Set` is $5$-progression-free (line-free in
$\mathbb{F}_5^3$). -/
theorem isAPFree_fig70Set : IsAPFree 5 (fig70Set : Set (Fin 3 → ZMod 5)) := by
  rw [isAPFree_iff]
  intro a b hb hap
  obtain ⟨hmem, u, hu0, huv⟩ := normalize3D_spec hb
  set d := normalize3D b
  have hline : ∃ t : ZMod 5, a + t • d ∉ fig70Set := by
    have hshift : ∀ s : ZMod 5, (∃ t : ZMod 5, (a - s • d) + t • d ∉ fig70Set) →
        ∃ t : ZMod 5, a + t • d ∉ fig70Set := by
      rintro s ⟨t, ht⟩; refine ⟨t - s, fun hmem ↦ ht ?_⟩
      rwa [show a - s • d + t • d = a + (t - s) • d by rw [sub_smul]; abel]
    rcases mem_normNormals3D_iff.mp hmem with hd | ⟨c, hc⟩ | ⟨b1, b2, hbc⟩
    · refine hshift (a 2) ((line_misses_fig70_of_norm (a - a 2 • d) d hmem).2.2 ?_ ?_ ?_ ?_)
      all_goals simp [hd]
    · refine hshift (a 1) ((line_misses_fig70_of_norm (a - a 1 • d) d hmem).2.1 ?_ ?_ ?_)
      all_goals simp [← hc]
    · refine hshift (a 0) ((line_misses_fig70_of_norm (a - a 0 • d) d hmem).1 ?_ ?_)
      all_goals simp [← hbc]
  obtain ⟨t, ht⟩ := hline; let r : ZMod 5 := u⁻¹ * t
  have heq : a + (r.val : ℕ) • b = a + t • d := by
    rw [← Nat.cast_smul_eq_nsmul (ZMod 5), ZMod.natCast_zmod_val, ← huv, ← mul_smul]
    congr 1; congr 1
    simp only [r]; rw [mul_comm u⁻¹ t, mul_assoc, inv_mul_cancel₀ hu0, mul_one]
  exact ht (heq ▸ Finset.mem_coe.mp (hap ⟨r.val, r.val_lt⟩))

/-- Lower bound $r_5(\mathbb{F}_5^3) \ge 70$ from `fig70Set`. -/
theorem seventy_le_maxAPFreeCard_five_three : 70 ≤ maxAPFreeCard 5 3 (ZMod 5) :=
  card_fig70Set ▸ isAPFree_fig70Set.card_le_maxAPFreeCard

/-- Asymptotic growth base lower bound $\alpha_5 \ge 4.121$. -/
theorem asympBase_five_ge : (4.121 : ℝ) ≤ asympBase 5 := by
  have hpow : (4.121 : ℝ) ^ (3 : ℕ) ≤ (70 : ℝ) := by norm_num
  have hcard : (70 : ℝ) ≤ (maxAPFreeCard 5 3 (ZMod 5) : ℝ) := by
    exact_mod_cast seventy_le_maxAPFreeCard_five_three
  have hle3 : (4.121 : ℝ) ≤ (maxAPFreeCard 5 3 (ZMod 5) : ℝ) ^ (1 / (3 : ℝ)) := by
    rw [one_div, Real.le_rpow_inv_iff_of_pos (by norm_num) (by positivity) (by norm_num)]
    exact_mod_cast hpow.trans hcard
  exact hle3.trans (rpow_maxAPFreeCard_le_asympBase (p := 5) (m := 3) (by decide))

end Papers.arxiv_2310_03382

end

