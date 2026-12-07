module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anindya Bijoy Das, Aditya Ramamoorthy,
   David J. Love, Christopher G. Brinton, "Distributed Matrix Computations with Low-weight
   Encodings", arXiv:2301.12685 (v3), https://arxiv.org/abs/2301.12685v3. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_12685.CyclicWindow
public import Papers.arxiv_2301_12685.RearrangedClasses

/-!
# Algorithm 2 Supports, Worker Residue Classes, and Claim 2

This module formalizes the Algorithm 2 cyclic supports and worker residue classes `\calM_q`, the
Section IV-A1 cyclic `A`-block union example (`n = 27`), and both the lower bound and exact
`IsLeast` attainment of Claim 2 from Anindya Bijoy Das, Aditya
Ramamoorthy, David J. Love, and Christopher G. Brinton, *"Distributed Matrix Computations with
Low-weight Encodings"* (`arXiv:2301.12685v3`), proved under standard Lean axioms.

## Main declarations

* `matMatSupportA`, `matMatSupportB`, `matMatUnknownSupport`, `workerClass`: Algorithm 2 cyclic
  supports and worker residue classes `\calM_q` (`q : Fin k_A`) of sizes `k_B` or `k_B + 1`.
* `hasUniformEncodingWeight_matMatSupportA`, `hasUniformEncodingWeight_matMatSupportB`,
  `matMatSupportA_eq_of_mem_workerClass`, `pairwiseDisjoint_workerClass`,
  `biUnion_workerClass_eq_univ`, `biUnion_inter_workerClass_eq`, `sum_card_inter_workerClass`,
  `card_workerClass_of_lt`, `card_workerClass_of_ge`, `card_workerClass_eq_or_eq`,
  `card_filter_card_workerClass_eq_succ`: encoding weight, disjoint partition, and residue-class
  cardinality theorems.
* `example4_cyclicA_n27`: `n = 27` (`k_A = 6, k_B = 4, s = 3, ω_A = ω_B = 2`) verification of the
  Section IV-A1 cyclic `A`-block union example on `{0, 1, 3}`.
* `workerDivModIndex`, `perBlockBound_le_card_biUnion_matMatSupportB`,
  `biUnion_matMatUnknownSupport_of_subset_workerClass`, `claim_cyclicB`,
  `isLeast_card_biUnion_matMatUnknownSupport`, `claim_cyclicB_subscript_zero_discrepancy_n27`:
  Claim 2 lower bound, exact `IsLeast` attainment, and `|\calM_0|` vs `|\calM_q|` witness.

## Source correspondence

* `\label{Alg:New_matmat}` (Algorithm 2) -> `matMatSupportA`, `matMatSupportB`,
  `matMatUnknownSupport`, `workerClass`.
* Section IV-A1 Example after Claim 1 (`longer_version_for_arxiv.tex`, lines 637--642) ->
  `example4_cyclicA_n27`.
* `\label{claim:cyclicB}` (Claim 2) -> `workerDivModIndex`,
  `perBlockBound_le_card_biUnion_matMatSupportB`,
  `biUnion_matMatUnknownSupport_of_subset_workerClass`, `claim_cyclicB`,
  `isLeast_card_biUnion_matMatUnknownSupport`, `claim_cyclicB_subscript_zero_discrepancy_n27`.

## Formalization Notes

* Claim 2 (`\label{claim:cyclicB}`, `longer_version_for_arxiv.tex`, lines 646--656,
  `arXiv:2301.12685v3`) prints `|\calM_0|` in its branch conditions while quantifying over
  `\calM_q` (and `\label{eq:rhozero}` prints `|\calM_q|` on `\tilde{\calM}_0`); the true minimum
  depends on `(workerClass k_A k_B s q).card` (`isLeast_card_biUnion_matMatUnknownSupport`; `4 ≠ 6`
  at `q = 3`, `δ = 2` on `(6, 4, 3, 2, 2)` in `claim_cyclicB_subscript_zero_discrepancy_n27`).
-/

public section

namespace Papers.arxiv_2301_12685

/-! ### Section IV-A: Algorithm 2 Supports and Worker Classes -/

/-- The cyclic `A`-block support `{w, w + 1, ..., w + ω_A - 1} mod k_A` of worker `w`. -/
def matMatSupportA (k_A k_B s ω_A : ℕ) [NeZero k_A] (w : Fin (k_A * k_B + s)) : Finset (Fin k_A) :=
  cyclicWindow k_A ω_A w.val
/-- Definitional expansion of `matMatSupportA`. -/
theorem matMatSupportA_def (k_A k_B s ω_A : ℕ) [NeZero k_A] (w : Fin (k_A * k_B + s)) :
    matMatSupportA k_A k_B s ω_A w = cyclicWindow k_A ω_A w.val := by rfl
/-- The cardinality of `matMatSupportA k_A k_B s ω_A w` equals `min ω_A k_A`. -/
@[simp, grind =] theorem card_matMatSupportA (k_A k_B s ω_A : ℕ) [NeZero k_A]
    (w : Fin (k_A * k_B + s)) : (matMatSupportA k_A k_B s ω_A w).card = min ω_A k_A := by
  rw [matMatSupportA_def, card_cyclicWindow]
/-- `matMatSupportA k_A k_B s ω_A` assigns uniform encoding weight `min ω_A k_A` across workers. -/
theorem hasUniformEncodingWeight_matMatSupportA (k_A k_B s ω_A : ℕ) [NeZero k_A] :
    HasUniformEncodingWeight (matMatSupportA k_A k_B s ω_A) (min ω_A k_A) := by
  rw [hasUniformEncodingWeight_iff]; exact card_matMatSupportA k_A k_B s ω_A

/-- The cyclic `B`-block support `{⌊w / k_A⌋, ..., ⌊w / k_A⌋ + ω_B - 1} mod k_B` of worker `w`. -/
def matMatSupportB (k_A k_B s ω_B : ℕ) [NeZero k_B] (w : Fin (k_A * k_B + s)) : Finset (Fin k_B) :=
  cyclicWindow k_B ω_B (w.val / k_A)
/-- Definitional expansion of `matMatSupportB`. -/
theorem matMatSupportB_def (k_A k_B s ω_B : ℕ) [NeZero k_B] (w : Fin (k_A * k_B + s)) :
    matMatSupportB k_A k_B s ω_B w = cyclicWindow k_B ω_B (w.val / k_A) := by rfl
/-- The cardinality of `matMatSupportB k_A k_B s ω_B w` equals `min ω_B k_B`. -/
@[simp, grind =] theorem card_matMatSupportB (k_A k_B s ω_B : ℕ) [NeZero k_B]
    (w : Fin (k_A * k_B + s)) : (matMatSupportB k_A k_B s ω_B w).card = min ω_B k_B := by
  rw [matMatSupportB_def, card_cyclicWindow]
/-- `matMatSupportB k_A k_B s ω_B` assigns uniform encoding weight `min ω_B k_B` across workers. -/
theorem hasUniformEncodingWeight_matMatSupportB (k_A k_B s ω_B : ℕ) [NeZero k_B] :
    HasUniformEncodingWeight (matMatSupportB k_A k_B s ω_B) (min ω_B k_B) := by
  rw [hasUniformEncodingWeight_iff]; exact card_matMatSupportB k_A k_B s ω_B

/-- Product support of participating unknown block-product indices `(u, v)` in worker `w`. -/
def matMatUnknownSupport (k_A k_B s ω_A ω_B : ℕ) [NeZero k_A] [NeZero k_B]
    (w : Fin (k_A * k_B + s)) : Finset (Fin k_A × Fin k_B) :=
  matMatSupportA k_A k_B s ω_A w ×ˢ matMatSupportB k_A k_B s ω_B w
/-- Definitional expansion of `matMatUnknownSupport`. -/
theorem matMatUnknownSupport_def (k_A k_B s ω_A ω_B : ℕ) [NeZero k_A] [NeZero k_B]
    (w : Fin (k_A * k_B + s)) : matMatUnknownSupport k_A k_B s ω_A ω_B w =
      matMatSupportA k_A k_B s ω_A w ×ˢ matMatSupportB k_A k_B s ω_B w := by rfl
/-- Membership characterization for `matMatUnknownSupport k_A k_B s ω_A ω_B w`. -/
@[simp, grind =] theorem mem_matMatUnknownSupport_iff {k_A k_B s ω_A ω_B : ℕ}
    [NeZero k_A] [NeZero k_B] {w : Fin (k_A * k_B + s)} {p : Fin k_A × Fin k_B} :
    p ∈ matMatUnknownSupport k_A k_B s ω_A ω_B w ↔
      p.1 ∈ matMatSupportA k_A k_B s ω_A w ∧ p.2 ∈ matMatSupportB k_A k_B s ω_B w := by
  rw [matMatUnknownSupport_def, Finset.mem_product]
/-- The cardinality of `matMatUnknownSupport k_A k_B s ω_A ω_B w` is `min ω_A k_A * min ω_B k_B`. -/
@[simp, grind =] theorem card_matMatUnknownSupport (k_A k_B s ω_A ω_B : ℕ)
    [NeZero k_A] [NeZero k_B] (w : Fin (k_A * k_B + s)) :
    (matMatUnknownSupport k_A k_B s ω_A ω_B w).card = min ω_A k_A * min ω_B k_B := by
  rw [matMatUnknownSupport_def, Finset.card_product, card_matMatSupportA, card_matMatSupportB]

/-- The `q`-th worker residue class `{w : Fin (k_A * k_B + s) | w.val % k_A = q.val}`. -/
def workerClass (k_A k_B s : ℕ) (q : Fin k_A) : Finset (Fin (k_A * k_B + s)) :=
  Finset.univ.filter (fun w : Fin (k_A * k_B + s) ↦ w.val % k_A = q.val)
/-- Definitional expansion of `workerClass`. -/
theorem workerClass_def (k_A k_B s : ℕ) (q : Fin k_A) : workerClass k_A k_B s q =
    Finset.univ.filter (fun w : Fin (k_A * k_B + s) ↦ w.val % k_A = q.val) := by rfl
/-- Membership characterization for `workerClass k_A k_B s q`. -/
@[simp, grind =] theorem mem_workerClass_iff {k_A k_B s : ℕ} {q : Fin k_A}
    {w : Fin (k_A * k_B + s)} : w ∈ workerClass k_A k_B s q ↔ w.val % k_A = q.val := by
  simp [workerClass_def]

/-- Every worker in `workerClass k_A k_B s q` receives `A`-support `cyclicWindow k_A ω_A q.val`. -/
theorem matMatSupportA_eq_of_mem_workerClass {k_A k_B s : ℕ} (ω_A : ℕ) [NeZero k_A]
    {q : Fin k_A} {w : Fin (k_A * k_B + s)} (hw : w ∈ workerClass k_A k_B s q) :
    matMatSupportA k_A k_B s ω_A w = cyclicWindow k_A ω_A q.val := by
  rw [matMatSupportA_def, ← cyclicWindow_mod_eq, mem_workerClass_iff.mp hw]

/-- The worker residue classes `workerClass k_A k_B s q` (`q : Fin k_A`) are pairwise disjoint. -/
theorem pairwiseDisjoint_workerClass (k_A k_B s : ℕ) :
    ((Finset.univ : Finset (Fin k_A)) : Set (Fin k_A)).PairwiseDisjoint (workerClass k_A k_B s) :=
  fun _ _ _ _ hne ↦ Finset.disjoint_left.mpr fun _ hw₁ hw₂ ↦
    hne (Fin.ext ((mem_workerClass_iff.mp hw₁).symm.trans (mem_workerClass_iff.mp hw₂)))

/-- The union of `workerClass k_A k_B s q` over all `q : Fin k_A` equals `Finset.univ`. -/
theorem biUnion_workerClass_eq_univ (k_A k_B s : ℕ) [NeZero k_A] :
    (Finset.univ : Finset (Fin k_A)).biUnion (workerClass k_A k_B s) = Finset.univ := by
  ext w; simp only [Finset.mem_biUnion, Finset.mem_univ, mem_workerClass_iff, true_and, iff_true]
  exact ⟨⟨w.val % k_A, Nat.mod_lt _ (NeZero.pos k_A)⟩, rfl⟩

/-- Any worker subset `W` equals the union of `W ∩ workerClass k_A k_B s q` across `Fin k_A`. -/
theorem biUnion_inter_workerClass_eq (k_A k_B s : ℕ) [NeZero k_A]
    (W : Finset (Fin (k_A * k_B + s))) :
    (Finset.univ : Finset (Fin k_A)).biUnion (fun q ↦ W ∩ workerClass k_A k_B s q) = W := by
  ext w; simp only [Finset.mem_biUnion, Finset.mem_univ, Finset.mem_inter, mem_workerClass_iff,
    true_and]
  exact ⟨fun ⟨_, hw, _⟩ ↦ hw, fun hw ↦ ⟨⟨w.val % k_A, Nat.mod_lt _ (NeZero.pos k_A)⟩, hw, rfl⟩⟩

/-- The sum of `(W ∩ workerClass k_A k_B s q).card` over `q : Fin k_A` equals `W.card`. -/
theorem sum_card_inter_workerClass (k_A k_B s : ℕ) [NeZero k_A]
    (W : Finset (Fin (k_A * k_B + s))) :
    ∑ q : Fin k_A, (W ∩ workerClass k_A k_B s q).card = W.card := by
  have hdisj : ((Finset.univ : Finset (Fin k_A)) : Set (Fin k_A)).PairwiseDisjoint
      (fun q ↦ W ∩ workerClass k_A k_B s q) := fun q₁ hq₁ q₂ hq₂ hne ↦
    (pairwiseDisjoint_workerClass k_A k_B s hq₁ hq₂ hne).mono
      Finset.inter_subset_right Finset.inter_subset_right
  rw [← Finset.card_biUnion hdisj, biUnion_inter_workerClass_eq]

private lemma val_eq_div_mul_add_of_mem_workerClass {k_A k_B s : ℕ}
    {q : Fin k_A} {w : Fin (k_A * k_B + s)} (hw : w ∈ workerClass k_A k_B s q) :
    w.val = (w.val / k_A) * k_A + q.val := by
  have hmod := mem_workerClass_iff.mp hw; have hdiv := Nat.div_add_mod' w.val k_A; omega
private lemma mul_add_val_lt_of_lt {k_A k_B s : ℕ} (q : Fin k_A) {j : ℕ} (hj : j < k_B) :
    j * k_A + q.val < k_A * k_B + s := by
  have h1 : (j + 1) * k_A ≤ k_B * k_A := Nat.mul_le_mul_right k_A hj
  have h2 : j * k_A + q.val < (j + 1) * k_A := by
    rw [Nat.add_one_mul]; exact Nat.add_lt_add_left q.isLt _
  have := Nat.mul_comm k_B k_A; omega
private def workerOfLt {k_A : ℕ} (k_B s : ℕ) (q : Fin k_A) (j : Fin k_B) : Fin (k_A * k_B + s) :=
  ⟨j.val * k_A + q.val, mul_add_val_lt_of_lt q j.isLt⟩
private lemma div_workerOfLt {k_A : ℕ} (k_B s : ℕ) [NeZero k_A] (q : Fin k_A) (j : Fin k_B) :
    (workerOfLt k_B s q j).val / k_A = j.val := by
  dsimp only [workerOfLt]; rw [Nat.mul_comm j.val k_A, Nat.mul_add_div (NeZero.pos k_A),
    Nat.div_eq_of_lt q.isLt, Nat.add_zero]
private lemma workerOfLt_injective {k_A : ℕ} (k_B s : ℕ) [NeZero k_A] (q : Fin k_A) :
    Function.Injective (workerOfLt k_B s q) := fun j₁ j₂ h ↦
  Fin.ext (by rw [← div_workerOfLt k_B s q j₁, ← div_workerOfLt k_B s q j₂, h])
private lemma workerOfLt_mem_workerClass {k_A : ℕ} (k_B s : ℕ) (q : Fin k_A)
    (j : Fin k_B) : workerOfLt k_B s q j ∈ workerClass k_A k_B s q := by
  rw [mem_workerClass_iff]; dsimp only [workerOfLt]
  rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt q.isLt]
private lemma matMatSupportB_workerOfLt {k_A : ℕ} (k_B s ω_B : ℕ) [NeZero k_A] [NeZero k_B]
    (q : Fin k_A) (j : Fin k_B) :
    matMatSupportB k_A k_B s ω_B (workerOfLt k_B s q j) = cyclicWindow k_B ω_B j.val := by
  rw [matMatSupportB_def, div_workerOfLt]
private def workerLast {k_A : ℕ} (k_B : ℕ) {s : ℕ} {q : Fin k_A} (hq : q.val < s) :
    Fin (k_A * k_B + s) := ⟨k_A * k_B + q.val, Nat.add_lt_add_left hq _⟩
private lemma workerLast_mem_workerClass {k_A k_B s : ℕ} {q : Fin k_A}
    (hq : q.val < s) : workerLast k_B hq ∈ workerClass k_A k_B s q := by
  rw [mem_workerClass_iff]; dsimp only [workerLast]
  rw [Nat.mul_comm k_A k_B, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt q.isLt]
private lemma div_workerLast {k_A k_B s : ℕ} [NeZero k_A] {q : Fin k_A} (hq : q.val < s) :
    (workerLast k_B hq).val / k_A = k_B := by
  dsimp only [workerLast]; rw [Nat.mul_add_div (NeZero.pos k_A), Nat.div_eq_of_lt q.isLt]; rfl
private lemma workerLast_notMem_image {k_A k_B s : ℕ} [NeZero k_A] {q : Fin k_A}
    (hq : q.val < s) (S : Finset (Fin k_B)) : workerLast k_B hq ∉ S.image (workerOfLt k_B s q) := by
  rw [Finset.mem_image]; rintro ⟨j, _, hjEq⟩
  have hdiv := congrArg (fun w : Fin (k_A * k_B + s) ↦ w.val / k_A) hjEq
  rw [div_workerOfLt, div_workerLast] at hdiv; exact Nat.ne_of_lt j.isLt hdiv
private lemma div_le_kB_of_mem_workerClass {k_A k_B s : ℕ} (hs : s ≤ k_A)
    {q : Fin k_A} {w : Fin (k_A * k_B + s)} (hw : w ∈ workerClass k_A k_B s q) :
    w.val / k_A ≤ k_B := by
  have hval := val_eq_div_mul_add_of_mem_workerClass hw
  have hlt : w.val < (k_B + 1) * k_A := by
    rw [Nat.add_one_mul, Nat.mul_comm k_B k_A]; have := w.isLt; omega
  by_contra hgt; have := Nat.mul_le_mul_right k_A (show k_B + 1 ≤ w.val / k_A by omega); omega
private lemma div_lt_kB_of_mem_workerClass_of_ge {k_A k_B s : ℕ}
    {q : Fin k_A} (hq : s ≤ q.val) {w : Fin (k_A * k_B + s)}
    (hw : w ∈ workerClass k_A k_B s q) : w.val / k_A < k_B := by
  have hval := val_eq_div_mul_add_of_mem_workerClass hw
  have hlt : (w.val / k_A) * k_A < k_B * k_A := by
    have := lt_of_lt_of_le w.isLt (show k_A * k_B + s ≤ k_A * k_B + q.val by omega)
    have := Nat.mul_comm k_A k_B; omega
  by_contra hge; have := Nat.mul_le_mul_right k_A (Nat.le_of_not_lt hge); omega
private lemma workerClass_eq_image_of_ge {k_A k_B s : ℕ}
    {q : Fin k_A} (hq : s ≤ q.val) :
    workerClass k_A k_B s q = Finset.univ.image (workerOfLt k_B s q) := by
  ext w; simp only [Finset.mem_image, Finset.mem_univ, true_and]
  exact ⟨fun hw ↦ ⟨⟨w.val / k_A, div_lt_kB_of_mem_workerClass_of_ge hq hw⟩,
    Fin.ext (val_eq_div_mul_add_of_mem_workerClass hw).symm⟩,
    fun ⟨j, hj⟩ ↦ hj ▸ workerOfLt_mem_workerClass k_B s q j⟩
private lemma workerClass_eq_insert_image_of_lt {k_A k_B s : ℕ} (hs : s ≤ k_A)
    {q : Fin k_A} (hq : q.val < s) : workerClass k_A k_B s q =
      insert (workerLast k_B hq) (Finset.univ.image (workerOfLt k_B s q)) := by
  ext w; simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and]
  refine ⟨fun hw ↦ ?_, fun h ↦ h.elim (· ▸ workerLast_mem_workerClass hq)
    fun ⟨j, hj⟩ ↦ hj ▸ workerOfLt_mem_workerClass k_B s q j⟩
  rcases Nat.lt_or_eq_of_le (div_le_kB_of_mem_workerClass hs hw) with hlt | heq
  · exact Or.inr ⟨⟨w.val / k_A, hlt⟩, Fin.ext (val_eq_div_mul_add_of_mem_workerClass hw).symm⟩
  · left; apply Fin.ext; dsimp only [workerLast]
    rw [val_eq_div_mul_add_of_mem_workerClass hw, heq, Nat.mul_comm k_B k_A]

/-- When `s ≤ k_A` and `q.val < s`, `workerClass k_A k_B s q` has cardinality `k_B + 1`. -/
theorem card_workerClass_of_lt {k_A k_B s : ℕ} [NeZero k_A] (hs : s ≤ k_A)
    {q : Fin k_A} (hq : q.val < s) : (workerClass k_A k_B s q).card = k_B + 1 := by
  rw [workerClass_eq_insert_image_of_lt hs hq,
    Finset.card_insert_of_notMem (workerLast_notMem_image hq _),
    Finset.card_image_of_injective _ (workerOfLt_injective k_B s q), Finset.card_univ,
    Fintype.card_fin, Nat.add_comm]

/-- When `s ≤ q.val`, `workerClass k_A k_B s q` has cardinality `k_B`. -/
theorem card_workerClass_of_ge {k_A k_B s : ℕ} [NeZero k_A]
    {q : Fin k_A} (hq : s ≤ q.val) : (workerClass k_A k_B s q).card = k_B := by
  rw [workerClass_eq_image_of_ge hq,
    Finset.card_image_of_injective _ (workerOfLt_injective k_B s q), Finset.card_univ,
    Fintype.card_fin]

/-- When `s ≤ k_A`, every worker residue class has cardinality either `k_B` or `k_B + 1`. -/
theorem card_workerClass_eq_or_eq {k_A k_B s : ℕ} [NeZero k_A] (hs : s ≤ k_A) (q : Fin k_A) :
    (workerClass k_A k_B s q).card = k_B ∨ (workerClass k_A k_B s q).card = k_B + 1 := by
  by_cases hq : q.val < s
  · exact Or.inr (card_workerClass_of_lt hs hq)
  · exact Or.inl (card_workerClass_of_ge (Nat.le_of_not_lt hq))

/-- When `s ≤ k_A`, the number of worker residue classes of cardinality `k_B + 1` equals `s`. -/
theorem card_filter_card_workerClass_eq_succ {k_A k_B s : ℕ} [NeZero k_A] (hs : s ≤ k_A) :
    (Finset.univ.filter (fun q : Fin k_A ↦ (workerClass k_A k_B s q).card = k_B + 1)).card = s := by
  have hfilter : Finset.univ.filter (fun q : Fin k_A ↦ (workerClass k_A k_B s q).card = k_B + 1) =
      Finset.univ.filter (fun q : Fin k_A ↦ q.val < s) := by
    ext q; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨fun hcard ↦ ?_, card_workerClass_of_lt hs⟩
    by_contra hnot
    have := card_workerClass_of_ge (k_B := k_B) (Nat.le_of_not_lt hnot); omega
  rw [hfilter, card_filter_val_lt k_A s hs]

/-! ### Section IV-A1: Cyclic `A`-Block Union Example -/

/-- Cyclic `A`-block support verification on `(k_A, k_B, s, ω_A, ω_B) = (6, 4, 3, 2, 2)` for
worker classes `S = {0, 1, 3}`: individual cyclic windows `{0, 1}`, `{1, 2}`, `{3, 4}`, their
union `{0, 1, 2, 3, 4}` of cardinality `5` against the cyclic-union lower bound `4`, residue-class
sizes `(5, 5, 4)`, and uniform `matMatSupportA` assignment on each residue class. -/
theorem example4_cyclicA_n27 :
    let S : Finset (Fin 6) := {0, 1, 3}
    cyclicWindow 6 2 0 = ({0, 1} : Finset (Fin 6)) ∧
      cyclicWindow 6 2 1 = ({1, 2} : Finset (Fin 6)) ∧
      cyclicWindow 6 2 3 = ({3, 4} : Finset (Fin 6)) ∧
      S.biUnion (fun q ↦ cyclicWindow 6 2 q.val) = ({0, 1, 2, 3, 4} : Finset (Fin 6)) ∧
      (S.biUnion (fun q ↦ cyclicWindow 6 2 q.val)).card = 5 ∧
      2 + S.card - 1 = 4 ∧
      2 + S.card - 1 ≤ (S.biUnion (fun q ↦ cyclicWindow 6 2 q.val)).card ∧
      (workerClass 6 4 3 0).card = 5 ∧ (workerClass 6 4 3 1).card = 5 ∧
      (workerClass 6 4 3 3).card = 4 ∧
      ∀ q ∈ S, ∀ w ∈ workerClass 6 4 3 q,
        matMatSupportA 6 4 3 2 w = cyclicWindow 6 2 q.val := by
  dsimp only
  set S : Finset (Fin 6) := {0, 1, 3}
  have hw0 : cyclicWindow 6 2 0 = ({0, 1} : Finset (Fin 6)) := by
    simp only [cyclicWindow_def]; decide
  have hw1 : cyclicWindow 6 2 1 = ({1, 2} : Finset (Fin 6)) := by
    simp only [cyclicWindow_def]; decide
  have hw3 : cyclicWindow 6 2 3 = ({3, 4} : Finset (Fin 6)) := by
    simp only [cyclicWindow_def]; decide
  have hbi : S.biUnion (fun q ↦ cyclicWindow 6 2 q.val) = ({0, 1, 2, 3, 4} : Finset (Fin 6)) := by
    simp only [cyclicWindow_def]; decide
  have hcard : (S.biUnion (fun q ↦ cyclicWindow 6 2 q.val)).card = 5 := by rw [hbi]; decide
  have hS_card : S.card = 3 := by decide
  have hlb : 2 + S.card - 1 ≤ (S.biUnion (fun q ↦ cyclicWindow 6 2 q.val)).card :=
    claim_cyclicA (k_A := 6) (ω_A := 2) (by decide) (by decide) (S := S)
      (by rw [hS_card]; decide) (by rw [hS_card]; decide)
  refine ⟨hw0, hw1, hw3, hbi, hcard, by rw [hS_card], hlb, ?_, ?_, ?_, ?_⟩
  · exact card_workerClass_of_lt (by decide) (by decide)
  · exact card_workerClass_of_lt (by decide) (by decide)
  · exact card_workerClass_of_ge (by decide)
  · exact fun q _ w hw ↦ matMatSupportA_eq_of_mem_workerClass 2 hw

/-! ### Section IV-A1: Claim 2 Lower Bound and Exact Minimum Attainment -/

/-- The `B`-window starting residue `(w.val / k_A) mod k_B` of worker `w : Fin (k_A * k_B + s)`. -/
def workerDivModIndex (k_A k_B s : ℕ) [NeZero k_B] (w : Fin (k_A * k_B + s)) : Fin k_B :=
  ⟨(w.val / k_A) % k_B, Nat.mod_lt _ (NeZero.pos k_B)⟩
/-- Definitional expansion of `workerDivModIndex`. -/
theorem workerDivModIndex_def (k_A k_B s : ℕ) [NeZero k_B] (w : Fin (k_A * k_B + s)) :
    workerDivModIndex k_A k_B s w = ⟨(w.val / k_A) % k_B, Nat.mod_lt _ (NeZero.pos k_B)⟩ := by rfl
/-- Underlying natural-number residue `(w.val / k_A) % k_B` of `workerDivModIndex k_A k_B s w`. -/
@[simp, grind =] theorem val_workerDivModIndex (k_A k_B s : ℕ) [NeZero k_B]
    (w : Fin (k_A * k_B + s)) : (workerDivModIndex k_A k_B s w).val = (w.val / k_A) % k_B := by rfl
/-- Expressing `matMatSupportB` as the cyclic window starting at `workerDivModIndex`. -/
theorem matMatSupportB_eq_cyclicWindow_workerDivModIndex (k_A k_B s ω_B : ℕ) [NeZero k_B]
    (w : Fin (k_A * k_B + s)) : matMatSupportB k_A k_B s ω_B w =
      cyclicWindow k_B ω_B (workerDivModIndex k_A k_B s w).val := by
  rw [matMatSupportB_def, val_workerDivModIndex, cyclicWindow_mod_eq]

private lemma injOn_workerDivModIndex_of_div_lt {k_A k_B s : ℕ} [NeZero k_B]
    {q : Fin k_A} {W_q : Finset (Fin (k_A * k_B + s))}
    (hW_q : W_q ⊆ workerClass k_A k_B s q) (hdiv : ∀ w ∈ W_q, w.val / k_A < k_B) :
    Set.InjOn (workerDivModIndex k_A k_B s) (W_q : Set (Fin (k_A * k_B + s))) := by
  intro w₁ hw₁ w₂ hw₂ hEq; rw [Finset.mem_coe] at hw₁ hw₂
  have hval : (w₁.val / k_A) % k_B = (w₂.val / k_A) % k_B := congrArg Fin.val hEq
  rw [Nat.mod_eq_of_lt (hdiv w₁ hw₁), Nat.mod_eq_of_lt (hdiv w₂ hw₂)] at hval
  exact Fin.ext (by
    rw [val_eq_div_mul_add_of_mem_workerClass (hW_q hw₁),
      val_eq_div_mul_add_of_mem_workerClass (hW_q hw₂), hval])

/-- Per-class `B`-support lower bound: for any `W_q ⊆ workerClass k_A k_B s q`, the union of
`matMatSupportB k_A k_B s ω_B w` over `w ∈ W_q` has cardinality at least `perBlockBound`. -/
theorem perBlockBound_le_card_biUnion_matMatSupportB {k_A k_B s ω_B : ℕ}
    [NeZero k_A] [NeZero k_B] (hs : s ≤ k_A) (hω_B : 1 ≤ ω_B) (hω_Bk : ω_B ≤ k_B)
    {q : Fin k_A} {W_q : Finset (Fin (k_A * k_B + s))} (hW_q : W_q ⊆ workerClass k_A k_B s q) :
    perBlockBound ω_B k_B W_q.card (workerClass k_A k_B s q).card ≤
      (W_q.biUnion (matMatSupportB k_A k_B s ω_B)).card := by
  rcases Nat.eq_zero_or_pos W_q.card with h0 | hpos
  · rw [h0, perBlockBound_zero]; exact Nat.zero_le _
  · rcases eq_or_lt_of_le (Nat.succ_le_of_lt hpos) with h1 | h2
    · rw [← h1, perBlockBound_one]
      obtain ⟨w, rfl⟩ := Finset.card_eq_one.mp h1.symm
      rw [Finset.singleton_biUnion, card_matMatSupportB, Nat.min_eq_left hω_Bk]
    · set S_B := W_q.image (workerDivModIndex k_A k_B s)
      have hbi : W_q.biUnion (matMatSupportB k_A k_B s ω_B) =
          S_B.biUnion (fun j ↦ cyclicWindow k_B ω_B j.val) := by
        ext x; simp [S_B, matMatSupportB_eq_cyclicWindow_workerDivModIndex]
      have hcyc := card_biUnion_cyclicWindow_ge (k := k_B) (S := S_B) hω_B
        ((Finset.card_pos.mp hpos).image (workerDivModIndex k_A k_B s))
      rw [hbi]
      by_cases hc : (workerClass k_A k_B s q).card ≤ k_B
      · rw [perBlockBound_of_le h2 hc]
        have hq_ge : s ≤ q.val := by
          by_contra hlt
          have := card_workerClass_of_lt (k_B := k_B) hs (Nat.lt_of_not_le hlt); omega
        have hinj := injOn_workerDivModIndex_of_div_lt hW_q fun w hw ↦
          div_lt_kB_of_mem_workerClass_of_ge hq_ge (hW_q hw)
        rwa [Finset.card_image_of_injOn hinj] at hcyc
      · rw [perBlockBound_of_gt h2 (Nat.lt_of_not_le hc)]
        have hq_lt : q.val < s := by
          by_contra hge; have := card_workerClass_of_ge (k_B := k_B) (Nat.le_of_not_lt hge); omega
        set W' := W_q.erase (workerLast k_B hq_lt)
        have hinj' := injOn_workerDivModIndex_of_div_lt
          (subset_trans (Finset.erase_subset _ _) hW_q) fun w hw ↦ by
            have hw_cl := hW_q (Finset.mem_of_mem_erase hw)
            rw [workerClass_eq_insert_image_of_lt hs hq_lt, Finset.mem_insert,
              Finset.mem_image] at hw_cl
            rcases hw_cl with rfl | ⟨j, _, rfl⟩
            · exact False.elim ((Finset.mem_erase.mp hw).1 rfl)
            · rw [div_workerOfLt]; exact j.isLt
        have hcard_le : W'.card ≤ S_B.card := by
          rw [← Finset.card_image_of_injOn hinj']
          exact Finset.card_le_card (Finset.image_subset_image (Finset.erase_subset _ _))
        have herase : W_q.card - 1 ≤ W'.card := by
          by_cases hm : workerLast k_B hq_lt ∈ W_q
          · simp [W', Finset.card_erase_of_mem hm]
          · simp [W', Finset.erase_eq_of_notMem hm]
        omega

/-- Within `workerClass k_A k_B s q`, the union of `matMatUnknownSupport` over `W_q` factors as the
product of `cyclicWindow k_A ω_A q.val` with the union of `matMatSupportB` over `W_q`. -/
theorem biUnion_matMatUnknownSupport_of_subset_workerClass
    {k_A k_B s ω_A ω_B : ℕ} [NeZero k_A] [NeZero k_B] {q : Fin k_A}
    {W_q : Finset (Fin (k_A * k_B + s))} (hW_q : W_q ⊆ workerClass k_A k_B s q) :
    W_q.biUnion (matMatUnknownSupport k_A k_B s ω_A ω_B) =
      cyclicWindow k_A ω_A q.val ×ˢ W_q.biUnion (matMatSupportB k_A k_B s ω_B) := by
  ext ⟨u, v⟩; simp only [Finset.mem_biUnion, mem_matMatUnknownSupport_iff, Finset.mem_product]
  refine ⟨fun ⟨w, hw, hu, hv⟩ ↦ ?_, fun ⟨hu, w, hw, hv⟩ ↦ ⟨w, hw, ?_, hv⟩⟩
  · rw [matMatSupportA_eq_of_mem_workerClass ω_A (hW_q hw)] at hu; exact ⟨hu, w, hw, hv⟩
  · rwa [matMatSupportA_eq_of_mem_workerClass ω_A (hW_q hw)]

/-- Per-class unknown-count lower bound: for any `W_q ⊆ workerClass k_A k_B s q`, the number of
participating unknown block pairs in `W_q` is at least `ω_A * perBlockBound`. -/
theorem claim_cyclicB {k_A k_B s ω_A ω_B : ℕ} [NeZero k_A] [NeZero k_B]
    (hs : s ≤ k_A) (hω_Ak : ω_A ≤ k_A) (hω_B : 1 ≤ ω_B) (hω_Bk : ω_B ≤ k_B)
    {q : Fin k_A} {W_q : Finset (Fin (k_A * k_B + s))} (hW_q : W_q ⊆ workerClass k_A k_B s q) :
    ω_A * perBlockBound ω_B k_B W_q.card (workerClass k_A k_B s q).card ≤
      (W_q.biUnion (matMatUnknownSupport k_A k_B s ω_A ω_B)).card := by
  rw [biUnion_matMatUnknownSupport_of_subset_workerClass hW_q, Finset.card_product,
    card_cyclicWindow, Nat.min_eq_left hω_Ak]
  exact Nat.mul_le_mul_left ω_A (perBlockBound_le_card_biUnion_matMatSupportB hs hω_B hω_Bk hW_q)

private lemma card_biUnion_cyclicWindow_zero {k ω m : ℕ} [NeZero k]
    (hω : 1 ≤ ω) (hm1 : 1 ≤ m) (hmk : m ≤ k) :
    ((cyclicWindow k m 0).biUnion (fun j ↦ cyclicWindow k ω j.val)).card = min (ω + m - 1) k := by
  have h0 : (⟨0, NeZero.pos k⟩ : Fin k) ∈ cyclicWindow k m 0 :=
    mem_cyclicWindow_iff.mpr ⟨0, hm1, Nat.zero_mod k⟩
  refine le_antisymm ((Finset.card_le_card ?_).trans_eq (card_biUnion_range_cyclicWindow hω hm1 0))
    (by simpa only [card_cyclicWindow, Nat.min_eq_left hmk] using
      card_biUnion_cyclicWindow_ge hω ⟨⟨0, NeZero.pos k⟩, h0⟩)
  intro x hx; rw [Finset.mem_biUnion] at hx ⊢; rcases hx with ⟨j, hj, hxj⟩
  rcases mem_cyclicWindow_iff.mp hj with ⟨u, hu, hju⟩
  refine ⟨u, Finset.mem_range.mpr hu, ?_⟩; rwa [← cyclicWindow_mod_eq, hju]
private lemma biUnion_image_workerOfLt_matMatSupportB {k_A k_B s ω_B : ℕ}
    [NeZero k_A] [NeZero k_B] (q : Fin k_A) (S : Finset (Fin k_B)) :
    (S.image (workerOfLt k_B s q)).biUnion (matMatSupportB k_A k_B s ω_B) =
      S.biUnion (fun j ↦ cyclicWindow k_B ω_B j.val) := by ext x; simp [matMatSupportB_workerOfLt]
private lemma exists_subset_workerClass_card_biUnion_matMatSupportB
    {k_A k_B s ω_B δ : ℕ} [NeZero k_A] [NeZero k_B]
    (hs : s ≤ k_A) (hω_B : 1 ≤ ω_B) (hω_Bk : ω_B ≤ k_B) (q : Fin k_A)
    (hδ1 : 1 ≤ δ) (hδc : δ ≤ (workerClass k_A k_B s q).card) :
    ∃ W_q ⊆ workerClass k_A k_B s q, W_q.card = δ ∧
      (W_q.biUnion (matMatSupportB k_A k_B s ω_B)).card =
        perBlockBound ω_B k_B δ (workerClass k_A k_B s q).card := by
  by_cases hq : s ≤ q.val
  · have hcard := card_workerClass_of_ge (k_B := k_B) hq
    have hδk : δ ≤ k_B := hcard ▸ hδc
    refine ⟨(cyclicWindow k_B δ 0).image (workerOfLt k_B s q),
      Finset.image_subset_iff.mpr fun j _ ↦ workerOfLt_mem_workerClass k_B s q j, ?_, ?_⟩
    · rw [Finset.card_image_of_injective _ (workerOfLt_injective k_B s q), card_cyclicWindow,
        Nat.min_eq_left hδk]
    · rw [biUnion_image_workerOfLt_matMatSupportB, card_biUnion_cyclicWindow_zero hω_B hδ1 hδk,
        hcard]
      rcases eq_or_lt_of_le hδ1 with rfl | hδ2
      · rw [perBlockBound_one, Nat.add_sub_cancel, Nat.min_eq_left hω_Bk]
      · rw [perBlockBound_of_le hδ2 le_rfl]
  · have hq_lt : q.val < s := Nat.lt_of_not_ge hq
    have hcard := card_workerClass_of_lt (k_B := k_B) hs hq_lt
    rcases eq_or_lt_of_le hδ1 with rfl | hδ2
    · refine ⟨{workerOfLt k_B s q ⟨0, NeZero.pos k_B⟩},
        Finset.singleton_subset_iff.mpr (workerOfLt_mem_workerClass k_B s q _),
        Finset.card_singleton _, ?_⟩
      rw [Finset.singleton_biUnion, card_matMatSupportB, Nat.min_eq_left hω_Bk, perBlockBound_one]
    · have hm1 : 1 ≤ δ - 1 := by omega
      have hmk : δ - 1 ≤ k_B := by omega
      set S := cyclicWindow k_B (δ - 1) 0
      refine ⟨insert (workerLast k_B hq_lt) (S.image (workerOfLt k_B s q)),
        Finset.insert_subset_iff.mpr ⟨workerLast_mem_workerClass hq_lt,
          Finset.image_subset_iff.mpr fun j _ ↦ workerOfLt_mem_workerClass k_B s q j⟩, ?_, ?_⟩
      · rw [Finset.card_insert_of_notMem (workerLast_notMem_image hq_lt S),
          Finset.card_image_of_injective _ (workerOfLt_injective k_B s q), card_cyclicWindow,
          Nat.min_eq_left hmk]; omega
      · have hwLast_B : matMatSupportB k_A k_B s ω_B (workerLast k_B hq_lt) =
            cyclicWindow k_B ω_B 0 := by
          rw [matMatSupportB_def, div_workerLast, ← cyclicWindow_mod_eq, Nat.mod_self]
        have h0_mem : (⟨0, NeZero.pos k_B⟩ : Fin k_B) ∈ S :=
          mem_cyclicWindow_iff.mpr ⟨0, hm1, Nat.zero_mod k_B⟩
        have hsub0 : cyclicWindow k_B ω_B 0 ⊆ S.biUnion (fun j ↦ cyclicWindow k_B ω_B j.val) :=
          Finset.subset_biUnion_of_mem (fun j : Fin k_B ↦ cyclicWindow k_B ω_B j.val) h0_mem
        rw [Finset.biUnion_insert, biUnion_image_workerOfLt_matMatSupportB, hwLast_B,
          Finset.union_eq_right.mpr hsub0, card_biUnion_cyclicWindow_zero hω_B hm1 hmk, hcard,
          perBlockBound_of_gt hδ2 (Nat.lt_succ_self k_B),
          show ω_B + (δ - 1) - 1 = ω_B + δ - 2 by omega]

/-- Exact minimum attainment of participating unknown block pairs over `δ`-subsets `W_q` of
`workerClass k_A k_B s q` (`s ≤ k_A`, `1 ≤ ω_A ≤ k_A`, `1 ≤ ω_B ≤ k_B`,
`1 ≤ δ ≤ (workerClass k_A k_B s q).card`). -/
theorem isLeast_card_biUnion_matMatUnknownSupport {k_A k_B s ω_A ω_B δ : ℕ}
    [NeZero k_A] [NeZero k_B] (hs : s ≤ k_A) (hω_A : 1 ≤ ω_A) (hω_Ak : ω_A ≤ k_A)
    (hω_B : 1 ≤ ω_B) (hω_Bk : ω_B ≤ k_B) (q : Fin k_A) (hδ1 : 1 ≤ δ)
    (hδc : δ ≤ (workerClass k_A k_B s q).card) :
    IsLeast
      {n : ℕ | ∃ W_q ⊆ workerClass k_A k_B s q,
        W_q.card = δ ∧ (W_q.biUnion (matMatUnknownSupport k_A k_B s ω_A ω_B)).card = n}
      (ω_A * perBlockBound ω_B k_B δ (workerClass k_A k_B s q).card) := by
  have hcardA : (cyclicWindow k_A ω_A q.val).card = ω_A :=
    le_antisymm (by rw [card_cyclicWindow]; exact Nat.min_le_left _ _)
      (by simpa using claim_cyclicA (S := {q}) hω_A hω_Ak (by simp) (by simp))
  constructor
  · obtain ⟨W_q, hW_sub, hW_card, hW_B⟩ :=
      exists_subset_workerClass_card_biUnion_matMatSupportB hs hω_B hω_Bk q hδ1 hδc
    refine ⟨W_q, hW_sub, hW_card, ?_⟩
    rw [biUnion_matMatUnknownSupport_of_subset_workerClass hW_sub, Finset.card_product,
      hcardA, hW_B]
  · rintro n ⟨W_q, hW_sub, rfl, rfl⟩; exact claim_cyclicB hs hω_Ak hω_B hω_Bk hW_sub

/-- Concrete witness on `(6, 4, 3, 2, 2)` showing that the minimum unknown count for `δ = 2` in
`workerClass 6 4 3 3` (`card = 4`, vs `card = 5` at `q = 0`) is `6` rather than `4`. -/
theorem claim_cyclicB_subscript_zero_discrepancy_n27 :
    (workerClass 6 4 3 0).card = 5 ∧ (workerClass 6 4 3 3).card = 4 ∧
      IsLeast {n : ℕ | ∃ W_q ⊆ workerClass 6 4 3 3,
        W_q.card = 2 ∧ (W_q.biUnion (matMatUnknownSupport 6 4 3 2 2)).card = n} 6 ∧
      2 * perBlockBound 2 4 2 (workerClass 6 4 3 0).card = 4 ∧
      2 * min (2 + 2 - 2) 4 = 4 ∧ 2 * min (2 + 2 - 2) 4 ≠ 6 := by
  have hc0 : (workerClass 6 4 3 0).card = 5 := by decide
  have hc3 : (workerClass 6 4 3 3).card = 4 := by decide
  have hLeast := isLeast_card_biUnion_matMatUnknownSupport (k_A := 6) (k_B := 4) (s := 3)
    (ω_A := 2) (ω_B := 2) (δ := 2) (by decide) (by decide) (by decide) (by decide) (by decide)
    3 (by decide) (by rw [hc3]; decide)
  rw [hc3, perBlockBound_of_le (by decide) le_rfl, show 2 * min (2 + 2 - 1) 4 = 6 by decide]
    at hLeast
  have hpb0 : 2 * perBlockBound 2 4 2 (workerClass 6 4 3 0).card = 4 := by
    rw [hc0, perBlockBound_of_gt (by decide) (by decide)]; decide
  exact ⟨hc0, hc3, hLeast, hpb0, by decide, by decide⟩

end Papers.arxiv_2301_12685
