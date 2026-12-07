module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aleksander J. Cianciara, Zachary Coleman,
   S. James Gates, Youngik Tom Lee, Ziyang Zhang, "$\cal N$=2 SUSY and the
   Hexipentisteriruncicantitruncated 7-Simplex", arXiv:2304.09830 (v2),
   https://arxiv.org/abs/2304.09830v2. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.ZMod.Basic
public import Papers.arxiv_2304_09830.Defs
public import Papers.arxiv_2304_09830.SupermultipletDefs
import Mathlib.Algebra.Field.ZMod
import Mathlib.GroupTheory.SpecificGroups.Alternating.Simple
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic.FinCases
import all Papers.arxiv_2304_09830.Defs
import all Papers.arxiv_2304_09830.SupermultipletDefs

/-!
# Ab-normal Cosets, Left vs. Right Hoppers, and the 168 Eight-Color Cosets

Formalizes Section 4 (`main.tex:1927-2080`) and Appendix Table 5 (`main.tex:2390-2593`) of
`arXiv:2304.09830v2` under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2304_09830

/-- Decidable predicate instance for `IsAbnormalCoset`. -/
instance instDecidablePredIsAbnormalCoset {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    (O : Subgroup G) [DecidablePred (· ∈ O)] : DecidablePred (IsAbnormalCoset O) :=
  fun KP ↦ decidable_of_iff _ (isAbnormalCoset_iff O KP).symm

private lemma univ_filter_ranaSubgroup_eq (n : ℕ) :
    Finset.univ.filter (· ∈ ranaSubgroup n) =
      (Finset.univ : Finset (Fin (2 ^ n))).image xorPerm := by ext σ; simp

private lemma rightCosetSet_ranaSubgroup_eq (n : ℕ) (g : Equiv.Perm (Fin (2 ^ n))) :
    rightCosetSet (ranaSubgroup n) g =
      (Finset.univ : Finset (Fin (2 ^ n))).image (fun v ↦ xorPerm v * g) := by
  ext σ; simp only [mem_rightCosetSet_iff, mem_ranaSubgroup_iff, Finset.mem_image,
    Finset.mem_univ, true_and]
  exact ⟨fun ⟨_, ⟨v, rfl⟩, h⟩ ↦ ⟨v, h⟩, fun ⟨v, h⟩ ↦ ⟨xorPerm v, ⟨v, rfl⟩, h⟩⟩

private lemma rightCosetSet_eq_of_mem {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    (H : Subgroup G) [DecidablePred (· ∈ H)] {g x : G} (hx : x ∈ rightCosetSet H g) :
    rightCosetSet H g = rightCosetSet H x := by
  rcases (mem_rightCosetSet_iff H g x).mp hx with ⟨h₀, hh₀, rfl⟩
  ext y; simp only [mem_rightCosetSet_iff]
  exact ⟨fun ⟨h, hh, hy⟩ ↦ ⟨h * h₀⁻¹, H.mul_mem hh (H.inv_mem hh₀), by rw [← hy]; group⟩,
    fun ⟨h, hh, hy⟩ ↦ ⟨h * h₀, H.mul_mem hh hh₀, by rw [← hy]; group⟩⟩

private abbrev p4 (a b c d : Fin 4) (h : Function.Injective ![a, b, c, d] := by decide) :
    Equiv.Perm (Fin 4) := mkPerm4 ![a, b, c, d] h

private abbrev p8 (a b c d e f g h : Fin 8)
    (hi : Function.Injective ![a, b, c, d, e, f, g, h] := by decide) : Equiv.Perm (Fin 8) :=
  mkPerm8 ![a, b, c, d, e, f, g, h] hi

/-! ### 1. 4D $\mathcal{N}=1$ Ab-normal Cosets and Tables 1--2 -/

/-- Equivalence between `IsNormalSubgroupPred` and `Subgroup.Normal`. -/
theorem isNormalSubgroupPred_iff_subgroupNormal {G : Type*} [Group G] (X : Subgroup G) :
    IsNormalSubgroupPred X ↔ X.Normal := by
  rw [isNormalSubgroupPred_iff]
  exact ⟨fun h ↦ ⟨fun x hx g ↦ by simpa [mul_assoc] using h x hx g⁻¹⟩,
    fun hN x hx g ↦ by simpa [mul_assoc] using hN.conj_mem x hx g⁻¹⟩

/-- Every right coset of a normal subgroup `H` is an ab-normal coset. -/
theorem isAbnormalCoset_of_normal {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    (H : Subgroup G) [DecidablePred (· ∈ H)] [hN : H.Normal] (g : G) :
    IsAbnormalCoset H (rightCosetSet H g) := by
  rw [isAbnormalCoset_iff]; refine ⟨⟨g, rfl⟩, fun x _ ↦ ?_⟩
  ext y; simp only [mem_rightCosetSet_iff, mem_leftCosetSet_iff]
  exact ⟨fun ⟨h, hh, hy⟩ ↦ ⟨x⁻¹ * h * x, by simpa [mul_assoc] using hN.conj_mem h hh x⁻¹,
      by rw [← hy]; group⟩,
    fun ⟨h, hh, hy⟩ ↦ ⟨x * h * x⁻¹, hN.conj_mem h hh x, by rw [← hy]; group⟩⟩

/-- Klein's Vierergruppe `ranaSubgroup 2` is a normal subgroup of `Equiv.Perm (Fin 4)`. -/
theorem normal_ranaSubgroup_two : (ranaSubgroup 2).Normal := by
  refine ⟨fun x hx g ↦ ?_⟩; rcases (mem_ranaSubgroup_iff _).mp hx with ⟨v, rfl⟩
  rw [mem_ranaSubgroup_iff]; revert g v; decide

/-- Family of all Kevin's Pizza slices $\mathrm{KP}^{(2^n)}_i = \mathcal{R}_{2^n} g$ in
$S_{2^n}$. -/
def kevinsPizzaCosets (n : ℕ) : Finset (Finset (Equiv.Perm (Fin (2 ^ n)))) :=
  Finset.univ.image (rightCosetSet (ranaSubgroup n))

lemma kevinsPizzaCosets_def (n : ℕ) :
    kevinsPizzaCosets n = Finset.univ.image (rightCosetSet (ranaSubgroup n)) := (rfl)

@[simp]
lemma mem_kevinsPizzaCosets_iff {n : ℕ} (KP : Finset (Equiv.Perm (Fin (2 ^ n)))) :
    KP ∈ kevinsPizzaCosets n ↔ ∃ g : Equiv.Perm (Fin (2 ^ n)),
      rightCosetSet (ranaSubgroup n) g = KP := by simp [kevinsPizzaCosets]

/-- Lightest `bkWeight` representatives for the six $S_4$ slices (`O/VM₃`, `VM₂`, `VM`, `TM`,
`CM`, `VM₁`). -/
def s4PizzaRep : Fin 6 → Equiv.Perm (Fin 4)
  | 0 => (vm3Quartet 0).perm | 1 => (vm2Quartet 0).perm | 2 => (vmQuartet 0).perm
  | 3 => (tmQuartet 0).perm  | 4 => (cmQuartet 0).perm  | 5 => (vm1Quartet 0).perm

/-- Explicit $6 \times 4$ ordered permutation array in $S_4$ (Table 1). -/
def s4Table1Entry : Fin 6 → Fin 4 → Equiv.Perm (Fin 4)
  | 0 => ![p4 0 1 2 3, p4 1 0 3 2, p4 2 3 0 1, p4 3 2 1 0]
  | 1 => ![p4 0 1 3 2, p4 1 0 2 3, p4 2 3 1 0, p4 3 2 0 1]
  | 2 => ![p4 0 2 1 3, p4 1 3 0 2, p4 2 0 3 1, p4 3 1 2 0]
  | 3 => ![p4 0 2 3 1, p4 1 3 2 0, p4 2 0 1 3, p4 3 1 0 2]
  | 4 => ![p4 0 3 1 2, p4 1 2 0 3, p4 2 1 3 0, p4 3 0 2 1]
  | 5 => ![p4 0 3 2 1, p4 1 2 3 0, p4 2 1 0 3, p4 3 0 1 2]

/-- Explicit $6 \times 4$ ordered permutation array in $S_4$ (Table 2). -/
def s4Table2Entry : Fin 6 → Fin 4 → Equiv.Perm (Fin 4)
  | 0 => ![p4 0 1 2 3, p4 1 0 3 2, p4 2 3 0 1, p4 3 2 1 0]
  | 1 => ![p4 0 1 3 2, p4 1 0 2 3, p4 3 2 0 1, p4 2 3 1 0]
  | 2 => ![p4 0 2 1 3, p4 2 0 3 1, p4 1 3 0 2, p4 3 1 2 0]
  | 3 => ![p4 0 2 3 1, p4 2 0 1 3, p4 3 1 0 2, p4 1 3 2 0]
  | 4 => ![p4 0 3 1 2, p4 3 0 2 1, p4 1 2 0 3, p4 2 1 3 0]
  | 5 => ![p4 0 3 2 1, p4 3 0 1 2, p4 2 1 0 3, p4 1 2 3 0]

/-- Verification of the six $S_4$ Kevin's Pizza cosets, Tables 1--2, and `IsAbnormalCoset`. -/
theorem s4_kevinsPizza_tables_and_abnormal :
    (kevinsPizzaCosets 2).card = 6 ∧
    kevinsPizzaCosets 2 =
      Finset.univ.image (fun r : Fin 6 ↦ rightCosetSet (ranaSubgroup 2) (s4PizzaRep r)) ∧
    (∀ r : Fin 6, ∀ j : Fin 4,
      s4Table1Entry r j = xorPerm (n := 2) j * s4PizzaRep r ∧
      s4Table2Entry r j = s4PizzaRep r * xorPerm (n := 2) j) ∧
    (∀ r : Fin 6,
      Finset.univ.image (s4Table1Entry r) = rightCosetSet (ranaSubgroup 2) (s4PizzaRep r) ∧
      Finset.univ.image (s4Table2Entry r) = leftCosetSet (ranaSubgroup 2) (s4PizzaRep r)) ∧
    (∀ g : Equiv.Perm (Fin 4),
      leftCosetSet (ranaSubgroup 2) g = rightCosetSet (ranaSubgroup 2) g) ∧
    (vmQuartet 0).perm * xorPerm (n := 2) 1 ≠ xorPerm (n := 2) 1 * (vmQuartet 0).perm ∧
    (∀ KP ∈ kevinsPizzaCosets 2, IsAbnormalCoset (ranaSubgroup 2) KP) := by
  have := normal_ranaSubgroup_two
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, fun KP hKP ↦ ?_⟩
  rcases (mem_kevinsPizzaCosets_iff KP).mp hKP with ⟨g, rfl⟩
  exact isAbnormalCoset_of_normal (ranaSubgroup 2) g

/-- Six 4D $\mathcal{N}=1$ quartets realize the six $S_4$ cosets, with index `0` lightest. -/
theorem s4_quartets_eq_kevinsPizza_and_lightest :
    (Finset.univ.image (fun i ↦ (vm3Quartet i).perm) =
      rightCosetSet (ranaSubgroup 2) (s4PizzaRep 0)) ∧
    (Finset.univ.image (fun i ↦ (vm2Quartet i).perm) =
      rightCosetSet (ranaSubgroup 2) (s4PizzaRep 1)) ∧
    (Finset.univ.image (fun i ↦ (vmQuartet i).perm) =
      rightCosetSet (ranaSubgroup 2) (s4PizzaRep 2)) ∧
    (Finset.univ.image (fun i ↦ (tmQuartet i).perm) =
      rightCosetSet (ranaSubgroup 2) (s4PizzaRep 3)) ∧
    (Finset.univ.image (fun i ↦ (cmQuartet i).perm) =
      rightCosetSet (ranaSubgroup 2) (s4PizzaRep 4)) ∧
    (Finset.univ.image (fun i ↦ (vm1Quartet i).perm) =
      rightCosetSet (ranaSubgroup 2) (s4PizzaRep 5)) ∧
    (∀ q ∈ [vm3Quartet, vm2Quartet, vmQuartet, tmQuartet, cmQuartet, vm1Quartet],
      ∀ i : Fin 4, i ≠ 0 → bkWeight (q 0).perm < bkWeight (q i).perm) := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, ?_⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false]
  rintro q (rfl | rfl | rfl | rfl | rfl | rfl) i hi <;> fin_cases i <;>
    first | exact absurd rfl hi | decide

/-! ### 2. Left vs. Right Hoppers in $S_8$ (Tables 3 and 4) -/

/-- Index `0` is uniquely lightest in `bkWeight` across all seven 4D $\mathcal{N}=2$ octets. -/
theorem s8Octets_zero_lightest_bkWeight :
    ∀ oct ∈ [ccOctet, ctOctet, cvOctet, tvOctet, ttOctet, vvOctet, origOctet],
      ∀ i : Fin 8, (bkWeight (oct 0).perm ≤ bkWeight (oct i).perm ∧
        (bkWeight (oct i).perm ≤ bkWeight (oct 0).perm → i = 0)) := by
  simp only [List.mem_cons, List.not_mem_nil, or_false]
  rintro oct (rfl | rfl | rfl | rfl | rfl | rfl | rfl) i <;> fin_cases i <;> decide

/-- Table 3: for all seven octets, `leftHopper (oct 0).perm (oct i).perm = xorPerm i`. -/
theorem s8Octets_leftHopper_table3 :
    (xorPerm (n := 3) 0 = mkPerm8 ![0,1,2,3,4,5,6,7] (by decide) ∧
     xorPerm (n := 3) 1 = mkPerm8 ![1,0,3,2,5,4,7,6] (by decide) ∧
     xorPerm (n := 3) 2 = mkPerm8 ![2,3,0,1,6,7,4,5] (by decide) ∧
     xorPerm (n := 3) 3 = mkPerm8 ![3,2,1,0,7,6,5,4] (by decide) ∧
     xorPerm (n := 3) 4 = mkPerm8 ![4,5,6,7,0,1,2,3] (by decide) ∧
     xorPerm (n := 3) 5 = mkPerm8 ![5,4,7,6,1,0,3,2] (by decide) ∧
     xorPerm (n := 3) 6 = mkPerm8 ![6,7,4,5,2,3,0,1] (by decide) ∧
     xorPerm (n := 3) 7 = mkPerm8 ![7,6,5,4,3,2,1,0] (by decide)) ∧
    ∀ oct ∈ [ccOctet, ctOctet, cvOctet, tvOctet, ttOctet, vvOctet, origOctet],
      (∀ i : Fin 8, leftHopper (oct 0).perm (oct i).perm = xorPerm (n := 3) i) ∧
      (Finset.univ.image (fun i : Fin 8 ↦ leftHopper (oct 0).perm (oct i).perm) =
        Finset.univ.filter (· ∈ ranaSubgroup 3)) ∧
      (Finset.univ.image (fun i : Fin 8 ↦ (oct i).perm) =
        rightCosetSet (ranaSubgroup 3) (oct 0).perm) := by
  refine ⟨by decide, ?_⟩; simp only [List.mem_cons, List.not_mem_nil, or_false]
  intro oct hoct; rw [univ_filter_ranaSubgroup_eq 3, rightCosetSet_ranaSubgroup_eq 3]
  rcases hoct with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    refine ⟨?_, by decide, by decide⟩ <;> (intro i; fin_cases i <;> decide)

/-- Explicit $7 \times 8$ array of right hoppers in $S_8$ (Table 4). -/
def s8Table4RightHopper : Fin 7 → Fin 8 → Equiv.Perm (Fin 8)
  | 0 => ![p8 0 1 2 3 4 5 6 7, p8 2 3 0 1 6 7 4 5, p8 3 2 1 0 7 6 5 4, p8 1 0 3 2 5 4 7 6,
           p8 4 5 6 7 0 1 2 3, p8 6 7 4 5 2 3 0 1, p8 7 6 5 4 3 2 1 0, p8 5 4 7 6 1 0 3 2]
  | 1 => ![p8 0 1 2 3 4 5 6 7, p8 2 3 0 1 7 6 5 4, p8 3 2 1 0 5 4 7 6, p8 1 0 3 2 6 7 4 5,
           p8 4 6 7 5 0 3 1 2, p8 7 5 4 6 2 1 3 0, p8 5 7 6 4 3 0 2 1, p8 6 4 5 7 1 2 0 3]
  | 2 => ![p8 0 1 2 3 4 5 6 7, p8 2 3 0 1 6 7 4 5, p8 3 2 1 0 5 4 7 6, p8 1 0 3 2 7 6 5 4,
           p8 6 5 4 7 2 1 0 3, p8 4 7 6 5 0 3 2 1, p8 7 4 5 6 1 2 3 0, p8 5 6 7 4 3 0 1 2]
  | 3 => ![p8 0 1 2 3 4 5 6 7, p8 3 2 1 0 6 7 4 5, p8 1 0 3 2 5 4 7 6, p8 2 3 0 1 7 6 5 4,
           p8 6 7 5 4 3 2 0 1, p8 4 5 7 6 0 1 3 2, p8 7 6 4 5 2 3 1 0, p8 5 4 6 7 1 0 2 3]
  | 4 => ![p8 0 1 2 3 4 5 6 7, p8 3 2 1 0 7 6 5 4, p8 1 0 3 2 5 4 7 6, p8 2 3 0 1 6 7 4 5,
           p8 4 5 6 7 0 1 2 3, p8 7 6 5 4 3 2 1 0, p8 5 4 7 6 1 0 3 2, p8 6 7 4 5 2 3 0 1]
  | 5 => ![p8 0 1 2 3 4 5 6 7, p8 2 3 0 1 6 7 4 5, p8 1 0 3 2 5 4 7 6, p8 3 2 1 0 7 6 5 4,
           p8 4 5 6 7 0 1 2 3, p8 6 7 4 5 2 3 0 1, p8 5 4 7 6 1 0 3 2, p8 7 6 5 4 3 2 1 0]
  | 6 => ![p8 0 1 2 3 4 5 6 7, p8 1 0 3 2 5 4 7 6, p8 2 3 0 1 6 7 4 5, p8 3 2 1 0 7 6 5 4,
           p8 4 5 6 7 0 1 2 3, p8 5 4 7 6 1 0 3 2, p8 6 7 4 5 2 3 0 1, p8 7 6 5 4 3 2 1 0]

/-- Entry-by-entry verification of all $7 \times 8$ right hoppers across the seven octets. -/
theorem s8Octets_rightHopper_table4 :
    (∀ i : Fin 8, rightHopper (ccOctet 0).perm (ccOctet i).perm = s8Table4RightHopper 0 i) ∧
    (∀ i : Fin 8, rightHopper (ctOctet 0).perm (ctOctet i).perm = s8Table4RightHopper 1 i) ∧
    (∀ i : Fin 8, rightHopper (cvOctet 0).perm (cvOctet i).perm = s8Table4RightHopper 2 i) ∧
    (∀ i : Fin 8, rightHopper (tvOctet 0).perm (tvOctet i).perm = s8Table4RightHopper 3 i) ∧
    (∀ i : Fin 8, rightHopper (ttOctet 0).perm (ttOctet i).perm = s8Table4RightHopper 4 i) ∧
    (∀ i : Fin 8, rightHopper (vvOctet 0).perm (vvOctet i).perm = s8Table4RightHopper 5 i) ∧
    (∀ i : Fin 8, rightHopper (origOctet 0).perm (origOctet i).perm =
      s8Table4RightHopper 6 i) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (intro i; fin_cases i <;> decide)

/-! ### 3. Normal Subgroups of $S_n$ ($n \ge 5$) and Hopper Equations -/

/-- Normal subgroups of `Equiv.Perm (Fin n)` for $n \ge 5$ are `⊥`, `A_n`, and `⊤`. -/
theorem normal_subgroups_perm_classification {n : ℕ} (hn : 5 ≤ n)
    (N : Subgroup (Equiv.Perm (Fin n))) [N.Normal] :
    N = ⊥ ∨ N = alternatingGroup (Fin n) ∨ N = ⊤ := by
  by_cases hbot : N = ⊥; · exact Or.inl hbot
  right; obtain ⟨g₀, hg₀N, hg₀ne⟩ : ∃ g ∈ N, g ≠ 1 := by
    by_contra! hall; exact hbot (eq_bot_iff.mpr fun g hg ↦ Subgroup.mem_bot.mpr (hall g hg))
  have hle : alternatingGroup (Fin n) ≤ N := Equiv.Perm.alternatingGroup_le_of_normal
    (by simpa using hn) ⟨⟨1, N.one_mem⟩, ⟨g₀, hg₀N⟩, fun h ↦ hg₀ne (congrArg Subtype.val h).symm⟩
  by_cases hA : N = alternatingGroup (Fin n); · exact Or.inl hA
  right; obtain ⟨σ, hσN, hσA⟩ : ∃ σ ∈ N, σ ∉ alternatingGroup (Fin n) := by
    by_contra! hall; exact hA (le_antisymm hall hle)
  have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr (by omega)
  rw [Subgroup.eq_top_iff']; intro τ
  by_cases hτ : τ ∈ alternatingGroup (Fin n); · exact hle hτ
  have hmul : τ * σ⁻¹ ∈ alternatingGroup (Fin n) := by
    rw [Subgroup.mul_mem_iff_of_index_two alternatingGroup.index_eq_two, inv_mem_iff]
    exact ⟨fun h ↦ absurd h hτ, fun h ↦ absurd h hσA⟩
  simpa using N.mul_mem (hle hmul) hσN

/-- For $m \ge 3$ ($2^m \ge 8 \ge 5$), `ranaSubgroup m` is not normal in
`Equiv.Perm (Fin (2 ^ m))`. -/
theorem ranaSubgroup_not_normal_of_classification {m : ℕ} (hm : 3 ≤ m) :
    ¬ (ranaSubgroup m).Normal := by
  intro hN
  have h8 : 8 ≤ 2 ^ m := le_trans (by decide : 8 ≤ 2 ^ 3) (Nat.pow_le_pow_right (by omega) hm)
  let a0 : Fin (2 ^ m) := ⟨0, by omega⟩; let a1 : Fin (2 ^ m) := ⟨1, by omega⟩
  let a2 : Fin (2 ^ m) := ⟨2, by omega⟩
  have h01 : a0 ≠ a1 := by simp [a0, a1]
  have h12 : a1 ≠ a2 := by simp [a1, a2]
  have h02 : a0 ≠ a2 := by simp [a0, a2]
  rcases normal_subgroups_perm_classification (by omega : 5 ≤ 2 ^ m) (ranaSubgroup m) with
      hbot | hA | htop
  · have h0 := congrArg (fun π ↦ (π a0).val)
      (Subgroup.mem_bot.mp (hbot ▸ (mem_ranaSubgroup_iff _).mpr ⟨a1, rfl⟩))
    simp [a0, a1, Equiv.Perm.one_apply] at h0
  · let c := Equiv.swap a0 a1 * Equiv.swap a1 a2
    have hcA : c ∈ alternatingGroup (Fin (2 ^ m)) :=
      Equiv.Perm.mul_mem_alternatingGroup_of_isSwap ⟨a0, a1, h01, rfl⟩ ⟨a1, a2, h12, rfl⟩
    rcases (mem_ranaSubgroup_iff _).mp (hA ▸ hcA) with ⟨v, hv⟩
    have h0 := congrArg (fun π ↦ (π a0).val) (hv ▸ xorPerm_self_mul v : c * c = 1)
    have h2 : c (c a0) = a2 := by
      simp [c, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne, h01, h02, h02.symm, h12.symm]
    rw [Equiv.Perm.mul_apply, h2, Equiv.Perm.one_apply] at h0; simp [a0, a2] at h0
  · rcases (mem_ranaSubgroup_iff _).mp (htop ▸ trivial : Equiv.swap a0 a1 ∈ _) with ⟨v, hv⟩
    have hv0 : v.val = 0 := by
      have h2 := congrArg (a2.val ^^^ ·) (show a2.val ^^^ v.val = a2.val by
        rw [← xorPerm_apply_val, hv, Equiv.swap_apply_of_ne_of_ne h02.symm h12.symm])
      rwa [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor] at h2
    have h0 := congrArg (fun π ↦ (π a0).val) hv
    rw [xorPerm_apply_val, hv0, Nat.xor_zero, Equiv.swap_apply_left] at h0; simp [a0, a1] at h0

/-- Left hopper set $\mathcal{H}^{(L)} = \{p g^{-1} \mid p \in \mathrm{KP}\}$ relative to
`g`. -/
def leftHopperSet {d : ℕ} (KP : Finset (Equiv.Perm (Fin d))) (g : Equiv.Perm (Fin d)) :
    Finset (Equiv.Perm (Fin d)) := KP.image (leftHopper g)

/-- Right hopper set $\mathcal{H}^{(R)} = \{g^{-1} p \mid p \in \mathrm{KP}\}$ relative to
`g`. -/
def rightHopperSet {d : ℕ} (KP : Finset (Equiv.Perm (Fin d))) (g : Equiv.Perm (Fin d)) :
    Finset (Equiv.Perm (Fin d)) := KP.image (rightHopper g)

lemma leftHopperSet_def {d : ℕ} (KP : Finset (Equiv.Perm (Fin d))) (g : Equiv.Perm (Fin d)) :
    leftHopperSet KP g = KP.image (leftHopper g) := (rfl)

lemma rightHopperSet_def {d : ℕ} (KP : Finset (Equiv.Perm (Fin d))) (g : Equiv.Perm (Fin d)) :
    rightHopperSet KP g = KP.image (rightHopper g) := (rfl)

@[simp]
lemma mem_leftHopperSet_iff {d : ℕ} (KP : Finset (Equiv.Perm (Fin d)))
    (g h : Equiv.Perm (Fin d)) :
    h ∈ leftHopperSet KP g ↔ ∃ p ∈ KP, leftHopper g p = h := by simp [leftHopperSet]

@[simp]
lemma mem_rightHopperSet_iff {d : ℕ} (KP : Finset (Equiv.Perm (Fin d)))
    (g h : Equiv.Perm (Fin d)) :
    h ∈ rightHopperSet KP g ↔ ∃ p ∈ KP, rightHopper g p = h := by simp [rightHopperSet]

/-- Left and right hopper reconstruction identities $g \mathcal{H}^{(R)} = \mathrm{KP}$ and
$\mathcal{H}^{(L)} g = \mathrm{KP}$. -/
theorem hopperSet_mul_reconstruction {d : ℕ} (KP : Finset (Equiv.Perm (Fin d)))
    (g : Equiv.Perm (Fin d)) :
    (rightHopperSet KP g).image (g * ·) = KP ∧
    (leftHopperSet KP g).image (· * g) = KP := by
  constructor <;> ext p <;> simp [rightHopperSet, leftHopperSet]

/-- For every `g ∈ rightCosetSet O p1`, the left hopper set relative to `g` equals `O`. -/
theorem leftHopperSet_rightCosetSet_eq {d : ℕ} (O : Subgroup (Equiv.Perm (Fin d)))
    [DecidablePred (· ∈ O)] (p1 : Equiv.Perm (Fin d)) {g : Equiv.Perm (Fin d)}
    (hg : g ∈ rightCosetSet O p1) :
    leftHopperSet (rightCosetSet O p1) g = Finset.univ.filter (· ∈ O) := by
  rcases (mem_rightCosetSet_iff O p1 g).mp hg with ⟨h₀, hh₀, rfl⟩
  ext x; simp only [mem_leftHopperSet_iff, mem_rightCosetSet_iff, leftHopper_apply_eq,
    Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun ⟨_, ⟨h, hh, rfl⟩, hx⟩ ↦ (show x = h * h₀⁻¹ by rw [← hx]; group) ▸
      O.mul_mem hh (O.inv_mem hh₀),
    fun hx ↦ ⟨(x * h₀) * p1, ⟨x * h₀, O.mul_mem hx hh₀, rfl⟩, by group⟩⟩

/-- Equal left and right hopper sets imply left/right multiplication by `g` reconstructs
`KP`. -/
theorem leftHopperSet_eq_rightHopperSet_mul_comm {d : ℕ} {KP : Finset (Equiv.Perm (Fin d))}
    {g : Equiv.Perm (Fin d)} (hEq : leftHopperSet KP g = rightHopperSet KP g) :
    (leftHopperSet KP g).image (· * g) = (leftHopperSet KP g).image (g * ·) ∧
    (leftHopperSet KP g).image (g * ·) = KP := by
  have h := hopperSet_mul_reconstruction KP g; exact ⟨by rw [h.2, hEq, h.1], by rw [hEq, h.1]⟩

private lemma rightCosetSet_eq_leftCosetSet_iff_mem_normalizer {d : ℕ}
    (O : Subgroup (Equiv.Perm (Fin d))) [DecidablePred (· ∈ O)] (g : Equiv.Perm (Fin d)) :
    rightCosetSet O g = leftCosetSet O g ↔
      g ∈ Subgroup.normalizer (O : Set (Equiv.Perm (Fin d))) := by
  rw [Subgroup.mem_normalizer_iff]; refine ⟨fun hEq h ↦ ⟨fun hh ↦ ?_, fun hh ↦ ?_⟩, fun hN ↦ ?_⟩
  · rcases (mem_rightCosetSet_iff O g _).mp (hEq ▸ (mem_leftCosetSet_iff O g _).mpr
      ⟨h, hh, rfl⟩) with ⟨k, hk, hkEq⟩
    rwa [show g * h * g⁻¹ = k by rw [← hkEq]; group]
  · rcases (mem_leftCosetSet_iff O g _).mp (hEq ▸ (mem_rightCosetSet_iff O g _).mpr
      ⟨g * h * g⁻¹, hh, rfl⟩) with ⟨k, hk, hkEq⟩
    rwa [show h = k from mul_left_cancel (a := g) (by rw [hkEq]; group)]
  · ext y; simp only [mem_rightCosetSet_iff, mem_leftCosetSet_iff]
    exact ⟨fun ⟨h, hh, hy⟩ ↦ ⟨g⁻¹ * h * g, (hN _).mpr (by rwa [show g * (g⁻¹ * h * g) * g⁻¹ = h
        by group]), by rw [← hy]; group⟩,
      fun ⟨h, hh, hy⟩ ↦ ⟨g * h * g⁻¹, (hN h).mp hh, by rw [← hy]; group⟩⟩

/-- Hopper and normalizer characterization of ab-normal cosets. -/
theorem isAbnormalCoset_rightCosetSet_iff {d : ℕ} (O : Subgroup (Equiv.Perm (Fin d)))
    [DecidablePred (· ∈ O)] (p1 : Equiv.Perm (Fin d)) :
    (IsAbnormalCoset O (rightCosetSet O p1) ↔
      leftHopperSet (rightCosetSet O p1) p1 = rightHopperSet (rightCosetSet O p1) p1) ∧
    (leftHopperSet (rightCosetSet O p1) p1 = rightHopperSet (rightCosetSet O p1) p1 ↔
      p1 ∈ Subgroup.normalizer (O : Set (Equiv.Perm (Fin d)))) := by
  have hp1 : p1 ∈ rightCosetSet O p1 :=
    (mem_rightCosetSet_iff O p1 p1).mpr ⟨1, O.one_mem, one_mul p1⟩
  have himgL : (leftHopperSet (rightCosetSet O p1) p1).image (p1 * ·) = leftCosetSet O p1 := by
    rw [leftHopperSet_rightCosetSet_eq O p1 hp1]; ext x
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
      mem_leftCosetSet_iff]
  have hNorm : leftHopperSet (rightCosetSet O p1) p1 = rightHopperSet (rightCosetSet O p1) p1 ↔
      p1 ∈ Subgroup.normalizer (O : Set (Equiv.Perm (Fin d))) := by
    rw [← (Finset.image_injective (mul_right_injective p1)).eq_iff, himgL,
      (hopperSet_mul_reconstruction (rightCosetSet O p1) p1).1, eq_comm,
      rightCosetSet_eq_leftCosetSet_iff_mem_normalizer]
  refine ⟨?_, hNorm⟩; rw [hNorm]
  refine ⟨fun hAb ↦ (rightCosetSet_eq_leftCosetSet_iff_mem_normalizer O p1).mp
    (((isAbnormalCoset_iff O _).mp hAb).2 p1 hp1), fun hN ↦ ?_⟩
  rw [isAbnormalCoset_iff]; refine ⟨⟨p1, rfl⟩, fun g hg ↦ ?_⟩
  rcases (mem_rightCosetSet_iff O p1 g).mp hg with ⟨h₀, hh₀, rfl⟩
  exact (rightCosetSet_eq_leftCosetSet_iff_mem_normalizer O (h₀ * p1)).mpr
    ((Subgroup.normalizer _).mul_mem (Subgroup.le_normalizer hh₀) hN)

/-- Unordered hopper-set comparison across the seven $\mathcal{N}=2$ octets. -/
theorem s8Octets_hopperSet_and_abnormal :
    (∀ oct ∈ [ccOctet, ttOctet, vvOctet, origOctet],
      Finset.univ.image (fun i : Fin 8 ↦ rightHopper (oct 0).perm (oct i).perm) =
        Finset.univ.image (fun i : Fin 8 ↦ leftHopper (oct 0).perm (oct i).perm) ∧
      IsAbnormalCoset (ranaSubgroup 3) (Finset.univ.image fun i : Fin 8 ↦ (oct i).perm)) ∧
    (∀ oct ∈ [ctOctet, cvOctet, tvOctet],
      Finset.univ.image (fun i : Fin 8 ↦ rightHopper (oct 0).perm (oct i).perm) ≠
        Finset.univ.image (fun i : Fin 8 ↦ leftHopper (oct 0).perm (oct i).perm) ∧
      ¬ IsAbnormalCoset (ranaSubgroup 3) (Finset.univ.image fun i : Fin 8 ↦ (oct i).perm)) := by
  have hcoset := s8Octets_leftHopper_table3.2
  have hiff (oct : Fin 8 → SignedPerm 8)
      (hrc : Finset.univ.image (fun i : Fin 8 ↦ (oct i).perm) =
        rightCosetSet (ranaSubgroup 3) (oct 0).perm) :
      IsAbnormalCoset (ranaSubgroup 3) (Finset.univ.image fun i : Fin 8 ↦ (oct i).perm) ↔
      Finset.univ.image (fun i : Fin 8 ↦ rightHopper (oct 0).perm (oct i).perm) =
        Finset.univ.image (fun i : Fin 8 ↦ leftHopper (oct 0).perm (oct i).perm) := by
    rw [hrc, (isAbnormalCoset_rightCosetSet_iff (ranaSubgroup 3) (oct 0).perm).1,
      leftHopperSet_def, rightHopperSet_def, ← hrc, Finset.image_image, Finset.image_image]
    exact eq_comm
  simp only [List.mem_cons, List.not_mem_nil, or_false]; refine ⟨?_, ?_⟩
  · rintro oct (rfl | rfl | rfl | rfl) <;>
      exact ⟨by decide, (hiff _ (hcoset _ (by simp)).2.2).mpr (by decide)⟩
  · rintro oct (rfl | rfl | rfl) <;>
      exact ⟨by decide, fun hAb ↦
        (by decide : _ ≠ _) ((hiff _ (hcoset _ (by simp)).2.2).mp hAb)⟩

/-! ### 4. $\mathrm{AGL}_n(\mathbb{F}_2)$ Normalizer, Exact Count 168, and Appendix Table 5 -/

private lemma mem_normalizer_rana_of_conj {n : ℕ} (g : Equiv.Perm (Fin (2 ^ n)))
    (h1 : ∀ v : Fin (2 ^ n), g * xorPerm v * g⁻¹ ∈ ranaSubgroup n) :
    g ∈ Subgroup.normalizer (ranaSubgroup n : Set (Equiv.Perm (Fin (2 ^ n)))) := by
  let S := (Finset.univ : Finset (Equiv.Perm (Fin (2 ^ n)))).filter (· ∈ ranaSubgroup n)
  let f : Equiv.Perm (Fin (2 ^ n)) → Equiv.Perm (Fin (2 ^ n)) := fun x ↦ g * x * g⁻¹
  have himg : S.image f = S := Finset.eq_of_subset_of_card_le
    (fun y hy ↦ by
      rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩
      rcases (mem_ranaSubgroup_iff _).mp (Finset.mem_filter.mp hx).2 with ⟨v, rfl⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1 v⟩)
    (Finset.card_image_of_injective S fun _ _ h ↦ mul_left_cancel (mul_right_cancel h)).ge
  rw [Subgroup.mem_normalizer_iff]; refine fun h ↦ ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
  · rcases (mem_ranaSubgroup_iff _).mp hx with ⟨v, rfl⟩; exact h1 v
  · have hh : f h ∈ S.image f := himg.symm ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩
    rcases Finset.mem_image.mp hh with ⟨x, hxS, hxg⟩
    exact mul_left_cancel (mul_right_cancel hxg) ▸ (Finset.mem_filter.mp hxS).2

/-- Binary-digit vector representation of `i : Fin (2 ^ n)` in `Fin n → ZMod 2`. -/
def finTwoPowToVec {n : ℕ} (i : Fin (2 ^ n)) : Fin n → ZMod 2 :=
  fun k ↦ if i.val.testBit k.val then 1 else 0

@[simp]
lemma finTwoPowToVec_apply {n : ℕ} (i : Fin (2 ^ n)) (k : Fin n) :
    finTwoPowToVec i k = if i.val.testBit k.val then 1 else 0 := (rfl)

/-- Equivalence between `Fin (2 ^ n)` and `Fin n → ZMod 2` via binary digits. -/
noncomputable def finTwoPowEquivVec (n : ℕ) : Fin (2 ^ n) ≃ (Fin n → ZMod 2) :=
  Equiv.ofBijective (finTwoPowToVec (n := n)) <|
    (Fintype.bijective_iff_injective_and_card _).mpr ⟨fun i j hij ↦ Fin.ext <|
      Nat.eq_of_testBit_eq fun m ↦ by
        by_cases hm : m < n
        · have hk := congrFun hij ⟨m, hm⟩; simp only [finTwoPowToVec_apply] at hk
          cases hi : i.val.testBit m <;> cases hj : j.val.testBit m <;>
            try { rw [hi, hj] at hk; exact absurd hk (by decide) } <;> rfl
        · have hp : 2 ^ n ≤ 2 ^ m := Nat.pow_le_pow_right (by omega) (by omega)
          rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le i.isLt hp),
            Nat.testBit_lt_two_pow (lt_of_lt_of_le j.isLt hp)],
      by simp [ZMod.card]⟩

@[simp]
lemma finTwoPowEquivVec_apply {n : ℕ} (i : Fin (2 ^ n)) (k : Fin n) :
    finTwoPowEquivVec n i k = if i.val.testBit k.val then 1 else 0 := (rfl)

@[simp]
lemma finTwoPowEquivVec_zero (n : ℕ) : finTwoPowEquivVec n 0 = 0 := by
  ext k; change (if (0 : Fin (2 ^ n)).val.testBit k.val then (1 : ZMod 2) else 0) = 0; simp

lemma finTwoPowEquivVec_xorPerm {n : ℕ} (v i : Fin (2 ^ n)) :
    finTwoPowEquivVec n (xorPerm v i) = finTwoPowEquivVec n i + finTwoPowEquivVec n v := by
  ext k; change (if (xorPerm v i).val.testBit k.val then (1 : ZMod 2) else 0) =
    (if i.val.testBit k.val then 1 else 0) + (if v.val.testBit k.val then 1 else 0)
  rw [xorPerm_apply_val, Nat.testBit_xor]
  cases i.val.testBit k.val <;> cases v.val.testBit k.val <;> decide

private noncomputable def affineToPerm {n : ℕ}
    (L : (Fin n → ZMod 2) ≃ₗ[ZMod 2] (Fin n → ZMod 2)) (c : Fin n → ZMod 2) :
    Equiv.Perm (Fin (2 ^ n)) :=
  xorPerm ((finTwoPowEquivVec n).symm c) * (finTwoPowEquivVec n).permCongr.symm L.toEquiv

@[simp]
private lemma finTwoPowEquivVec_affineToPerm {n : ℕ}
    (L : (Fin n → ZMod 2) ≃ₗ[ZMod 2] (Fin n → ZMod 2)) (c : Fin n → ZMod 2) (i : Fin (2 ^ n)) :
    finTwoPowEquivVec n (affineToPerm L c i) = L (finTwoPowEquivVec n i) + c := by
  rw [affineToPerm, Equiv.Perm.mul_apply, finTwoPowEquivVec_xorPerm]; simp

private lemma xorPerm_mul_affineToPerm_zero {n : ℕ} (v : Fin (2 ^ n))
    (L : (Fin n → ZMod 2) ≃ₗ[ZMod 2] (Fin n → ZMod 2)) :
    xorPerm v * affineToPerm L 0 = affineToPerm L (finTwoPowEquivVec n v) :=
  Equiv.ext fun i ↦ (finTwoPowEquivVec n).injective <| by
    simp [Equiv.Perm.mul_apply, finTwoPowEquivVec_xorPerm]

private lemma affineToPerm_eq_iff {n : ℕ}
    {L₁ L₂ : (Fin n → ZMod 2) ≃ₗ[ZMod 2] (Fin n → ZMod 2)} {c₁ c₂ : Fin n → ZMod 2} :
    affineToPerm L₁ c₁ = affineToPerm L₂ c₂ ↔ L₁ = L₂ ∧ c₁ = c₂ := by
  refine ⟨fun h ↦ ?_, by rintro ⟨rfl, rfl⟩; rfl⟩
  have hall (x) : L₁ x + c₁ = L₂ x + c₂ := by
    have hi := congrArg (fun π ↦ finTwoPowEquivVec n (π ((finTwoPowEquivVec n).symm x))) h
    simpa using hi
  have hc : c₁ = c₂ := by simpa using hall 0
  subst hc; exact ⟨LinearEquiv.ext fun x ↦ add_right_cancel (hall x), rfl⟩

private lemma affineToPerm_mem_normalizer {n : ℕ}
    (L : (Fin n → ZMod 2) ≃ₗ[ZMod 2] (Fin n → ZMod 2)) (c : Fin n → ZMod 2) :
    affineToPerm L c ∈
      Subgroup.normalizer (ranaSubgroup n : Set (Equiv.Perm (Fin (2 ^ n)))) := by
  let e := finTwoPowEquivVec n
  rw [show affineToPerm L c = xorPerm (e.symm c) * affineToPerm L 0 by
    rw [xorPerm_mul_affineToPerm_zero, Equiv.apply_symm_apply]]
  refine (Subgroup.normalizer _).mul_mem (Subgroup.le_normalizer ⟨e.symm c, rfl⟩)
    (mem_normalizer_rana_of_conj (affineToPerm L 0) fun v ↦ ⟨e.symm (L (e v)), Equiv.ext fun i ↦
      e.injective ?_⟩)
  have hinv : (affineToPerm L 0)⁻¹ = affineToPerm L.symm 0 := inv_eq_of_mul_eq_one_right <|
    Equiv.ext fun i ↦ e.injective (by simp [e])
  rw [eq_comm, hinv]; simp [e, finTwoPowEquivVec_xorPerm]

private lemma normalizer_xor_apply {n : ℕ} {g : Equiv.Perm (Fin (2 ^ n))}
    (hgN : g ∈ Subgroup.normalizer (ranaSubgroup n : Set (Equiv.Perm (Fin (2 ^ n)))))
    (hg0 : g 0 = 0) (v u : Fin (2 ^ n)) : g (xorPerm v u) = xorPerm (g v) (g u) := by
  have hginv0 : g⁻¹ 0 = 0 := by simpa using (congrArg (fun x ↦ g⁻¹ x) hg0).symm
  rcases (Subgroup.mem_normalizer_iff.mp hgN (xorPerm v)).mp ⟨v, rfl⟩ with ⟨w, hw⟩
  have hw0 : w = g v := by
    have hx0 : xorPerm w 0 = w := Fin.ext (by simp [xorPerm_apply_val])
    have hv0 : xorPerm v 0 = v := Fin.ext (by simp [xorPerm_apply_val])
    simpa [Equiv.Perm.mul_apply, hx0, hginv0, hv0] using congrArg (fun π ↦ π 0) hw
  subst hw0; simpa [Equiv.Perm.mul_apply] using (congrArg (fun π ↦ π (g u)) hw).symm

/-- Normalizer characterization over $\mathbb{F}_2^n$: `σ` normalizes `ranaSubgroup n` iff its
action under `finTwoPowEquivVec n` is affine (`x ↦ L x + c`). -/
theorem mem_ranaSubgroup_normalizer_iff_affine {n : ℕ} (σ : Equiv.Perm (Fin (2 ^ n))) :
    σ ∈ Subgroup.normalizer (ranaSubgroup n : Set (Equiv.Perm (Fin (2 ^ n)))) ↔
      ∃ (L : (Fin n → ZMod 2) ≃ₗ[ZMod 2] (Fin n → ZMod 2)) (c : Fin n → ZMod 2),
        ∀ i : Fin (2 ^ n), finTwoPowEquivVec n (σ i) = L (finTwoPowEquivVec n i) + c := by
  constructor
  · intro hσ; let g := xorPerm (σ 0) * σ; let e := finTwoPowEquivVec n
    have hgN := (Subgroup.normalizer _).mul_mem
      (Subgroup.le_normalizer ((mem_ranaSubgroup_iff _).mpr ⟨σ 0, rfl⟩)) hσ
    have hg0 : g 0 = 0 := Fin.ext (by simp [g, Equiv.Perm.mul_apply, xorPerm_apply_val])
    have hadd (x y : Fin n → ZMod 2) :
        e.permCongr g (x + y) = e.permCongr g x + e.permCongr g y := by
      calc e.permCongr g (x + y) = e (g (xorPerm (e.symm y) (e.symm x))) := by
            rw [← show e (xorPerm (e.symm y) (e.symm x)) = x + y by
              rw [finTwoPowEquivVec_xorPerm]; simp [e]]; simp [e, Equiv.permCongr_apply]
        _ = e (xorPerm (g (e.symm y)) (g (e.symm x))) := by rw [normalizer_xor_apply hgN hg0]
        _ = e.permCongr g x + e.permCongr g y := by
            rw [finTwoPowEquivVec_xorPerm]; simp [e, Equiv.permCongr_apply]
    have h0 : e (g (e.symm 0)) = 0 := by
      rw [← finTwoPowEquivVec_zero n, Equiv.symm_apply_apply, hg0, finTwoPowEquivVec_zero]
    let L : (Fin n → ZMod 2) ≃ₗ[ZMod 2] (Fin n → ZMod 2) :=
      { toFun := e.permCongr g, invFun := (e.permCongr g).symm, map_add' := hadd,
        left_inv := (e.permCongr g).left_inv, right_inv := (e.permCongr g).right_inv,
        map_smul' := fun a x ↦ by
          fin_cases a
          · change e (g (e.symm (0 • x))) = id 0 • e (g (e.symm x)); simpa using h0
          · change e (g (e.symm (1 • x))) = id 1 • e (g (e.symm x)); simp }
    refine ⟨L, e (σ 0), fun i ↦ ?_⟩
    have hσg : σ i = xorPerm (σ 0) (g i) := by
      simpa [Equiv.Perm.mul_apply] using congrArg (fun π ↦ π i)
        (by rw [← mul_assoc, xorPerm_self_mul, one_mul] : xorPerm (σ 0) * g = σ).symm
    rw [hσg, finTwoPowEquivVec_xorPerm]; congr 1
    change e (g i) = e.permCongr g (e i); simp [Equiv.permCongr_apply]
  · rintro ⟨L, c, hLc⟩
    rw [show σ = affineToPerm L c from Equiv.ext fun i ↦ (finTwoPowEquivVec n).injective
      (by rw [hLc i, finTwoPowEquivVec_affineToPerm])]
    exact affineToPerm_mem_normalizer L c

/-- Explicit bijection between `Subgroup.normalizer (ranaSubgroup n)` and `AGL_n(ZMod 2)`. -/
noncomputable def ranaNormalizerEquivAffine (n : ℕ) :
    Subgroup.normalizer (ranaSubgroup n : Set (Equiv.Perm (Fin (2 ^ n)))) ≃
      (((Fin n → ZMod 2) ≃ₗ[ZMod 2] (Fin n → ZMod 2)) × (Fin n → ZMod 2)) :=
  (Equiv.ofBijective
    (fun p : ((Fin n → ZMod 2) ≃ₗ[ZMod 2] (Fin n → ZMod 2)) × (Fin n → ZMod 2) ↦
      (⟨affineToPerm p.1 p.2, affineToPerm_mem_normalizer p.1 p.2⟩ :
        Subgroup.normalizer (ranaSubgroup n : Set (Equiv.Perm (Fin (2 ^ n))))))
    ⟨fun ⟨_, _⟩ ⟨_, _⟩ h ↦ by
        obtain ⟨rfl, rfl⟩ := affineToPerm_eq_iff.mp (Subtype.ext_iff.mp h); rfl,
     fun ⟨σ, hσ⟩ ↦ by
        rcases (mem_ranaSubgroup_normalizer_iff_affine σ).mp hσ with ⟨L, c, hLc⟩
        exact ⟨(L, c), Subtype.ext (Equiv.ext fun i ↦ (finTwoPowEquivVec n).injective
          (by rw [finTwoPowEquivVec_affineToPerm, hLc]))⟩⟩).symm

private lemma base_sum_succ {d m : ℕ} (h : Fin (m + 1) → ℕ) :
    ∑ i : Fin (m + 1), h i * d ^ (m + 1 - 1 - i.val) =
      h 0 * d ^ m + ∑ i : Fin m, h i.succ * d ^ (m - 1 - i.val) := by
  rw [Fin.sum_univ_succ]; simp only [Fin.val_zero, Nat.add_sub_cancel, Nat.sub_zero]
  congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_; congr 2; simp only [Fin.val_succ]; omega

private lemma sum_digits_lt_pow {d : ℕ} :
    ∀ {m : ℕ} {f : Fin m → ℕ}, (∀ j, f j < d) → ∑ j : Fin m, f j * d ^ (m - 1 - j.val) < d ^ m
  | 0, _, _ => by simp
  | m + 1, f, hf => by
    rw [base_sum_succ]
    exact lt_of_lt_of_le (Nat.add_lt_add_left (sum_digits_lt_pow (hf ·.succ)) _)
      (by rw [← Nat.add_one_mul, Nat.pow_succ']; exact Nat.mul_le_mul_right _ (hf 0))

private lemma base_sum_lt_of_first_diff {d : ℕ} :
    ∀ {m : ℕ} {f g : Fin m → ℕ}, (∀ j, f j < d) → ∀ k : Fin m,
      (∀ i : Fin m, i < k → f i = g i) → f k < g k →
      ∑ i : Fin m, f i * d ^ (m - 1 - i.val) < ∑ i : Fin m, g i * d ^ (m - 1 - i.val)
  | 0, _, _, _, k, _, _ => Fin.elim0 k
  | m + 1, f, g, hf, k, hprev, hlt => by
    rw [base_sum_succ f, base_sum_succ g]
    refine Fin.cases (fun hprev hlt ↦ lt_of_lt_of_le
      (Nat.add_lt_add_left (sum_digits_lt_pow (hf ·.succ)) _)
      (le_trans (by rw [← Nat.add_one_mul]; exact Nat.mul_le_mul_right _ hlt)
        (Nat.le_add_right _ _)))
      (fun k' hprev hlt ↦ by
        rw [hprev 0 (Fin.succ_pos _)]
        exact Nat.add_lt_add_left
          (base_sum_lt_of_first_diff (hf ·.succ) k'
            (fun i hi ↦ hprev i.succ (Fin.succ_lt_succ_iff.mpr hi)) hlt) _)
      k hprev hlt

private lemma bkWeight_lt_of_first_diff {d : ℕ} {σ τ : Equiv.Perm (Fin d)} (k : Fin d)
    (hprev : ∀ i : Fin d, i < k → σ i = τ i) (hlt : σ k < τ k) : bkWeight σ < bkWeight τ := by
  have hexpand (π : Equiv.Perm (Fin d)) : bkWeight π =
      (∑ i : Fin d, (π i).val * d ^ (d - 1 - i.val)) + ∑ i : Fin d, d ^ (d - 1 - i.val) := by
    rw [bkWeight_def, ← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hexpand σ, hexpand τ]; exact Nat.add_lt_add_right (base_sum_lt_of_first_diff
    (fun i ↦ (σ i).isLt) k (fun i hi ↦ congrArg Fin.val (hprev i hi)) hlt) _

/-- Every Kevin's Pizza right coset `rightCosetSet (ranaSubgroup n) σ` contains a unique element
fixing `0` (`xorPerm (σ 0) * σ`), which is its unique lightest `bkWeight` element. -/
theorem existsUnique_fixZero_and_lightest_bkWeight_in_rightCoset (n : ℕ)
    (σ : Equiv.Perm (Fin (2 ^ n))) :
    let g := xorPerm (σ 0) * σ
    g ∈ rightCosetSet (ranaSubgroup n) σ ∧ g 0 = 0 ∧
    (∀ h ∈ rightCosetSet (ranaSubgroup n) σ, h 0 = 0 → h = g) ∧
    (∀ h ∈ rightCosetSet (ranaSubgroup n) σ, h ≠ g → bkWeight g < bkWeight h) := by
  intro g
  have huniq : ∀ h ∈ rightCosetSet (ranaSubgroup n) σ, h 0 = 0 → h = g := fun h hh hh0 ↦ by
    rcases (mem_rightCosetSet_iff _ _ _).mp hh with ⟨_, ⟨v, rfl⟩, rfl⟩
    rw [show v = σ 0 from Fin.ext <| Nat.eq_of_testBit_eq fun m ↦ by
      have hm := congrArg (fun x : Fin (2 ^ n) ↦ x.val.testBit m) hh0
      simp only [Equiv.Perm.mul_apply, xorPerm_apply_val, Fin.val_zero, Nat.testBit_xor,
        Nat.zero_testBit, bne_eq_false_iff_eq] at hm
      exact hm.symm]
  have hg0 : g 0 = 0 := Fin.ext (by simp [g, Equiv.Perm.mul_apply, xorPerm_apply_val])
  exact ⟨(mem_rightCosetSet_iff _ _ _).mpr ⟨xorPerm (σ 0), ⟨σ 0, rfl⟩, rfl⟩, hg0, huniq,
    fun h hh hne ↦ bkWeight_lt_of_first_diff 0 (fun i hi ↦ absurd hi (Fin.not_lt_zero i))
      (by rw [hg0]; exact Fin.pos_iff_ne_zero.mpr (fun h0 ↦ hne (huniq h hh h0)))⟩

/-- Explicit bijection between ab-normal cosets of `ranaSubgroup n` and `GL_n(ZMod 2)`. -/
noncomputable def abnormalCosetEquivLinearEquiv (n : ℕ) :
    {KP : Finset (Equiv.Perm (Fin (2 ^ n))) // IsAbnormalCoset (ranaSubgroup n) KP} ≃
      ((Fin n → ZMod 2) ≃ₗ[ZMod 2] (Fin n → ZMod 2)) :=
  (Equiv.ofBijective
    (fun L : (Fin n → ZMod 2) ≃ₗ[ZMod 2] (Fin n → ZMod 2) ↦
      (⟨rightCosetSet (ranaSubgroup n) (affineToPerm L 0),
        let h := isAbnormalCoset_rightCosetSet_iff (ranaSubgroup n) (affineToPerm L 0)
        h.1.mpr (h.2.mpr (affineToPerm_mem_normalizer L 0))⟩ :
        {KP : Finset (Equiv.Perm (Fin (2 ^ n))) // IsAbnormalCoset (ranaSubgroup n) KP}))
    ⟨fun L₁ L₂ h ↦ by
        have hEq : rightCosetSet (ranaSubgroup n) (affineToPerm L₁ 0) =
            rightCosetSet (ranaSubgroup n) (affineToPerm L₂ 0) := congrArg Subtype.val h
        have hmem : affineToPerm L₁ 0 ∈ rightCosetSet (ranaSubgroup n) (affineToPerm L₂ 0) :=
          hEq ▸ (mem_rightCosetSet_iff _ _ _).mpr ⟨1, (ranaSubgroup n).one_mem, one_mul _⟩
        rcases (mem_rightCosetSet_iff _ _ _).mp hmem with ⟨_, ⟨v, rfl⟩, hv⟩
        rw [xorPerm_mul_affineToPerm_zero, eq_comm, affineToPerm_eq_iff] at hv; exact hv.1,
     fun ⟨KP, hKP⟩ ↦ by
        rcases ((isAbnormalCoset_iff _ _).mp hKP).1 with ⟨σ, rfl⟩
        have hiff := isAbnormalCoset_rightCosetSet_iff (ranaSubgroup n) σ
        rcases (mem_ranaSubgroup_normalizer_iff_affine σ).mp (hiff.2.mp (hiff.1.mp hKP)) with
          ⟨L, c, hLc⟩
        refine ⟨L, Subtype.ext (rightCosetSet_eq_of_mem (ranaSubgroup n)
          ((mem_rightCosetSet_iff _ _ _).mpr
            ⟨xorPerm ((finTwoPowEquivVec n).symm c), ⟨_, rfl⟩, ?_⟩))⟩
        rw [xorPerm_mul_affineToPerm_zero, Equiv.apply_symm_apply]
        exact Equiv.ext fun i ↦ (finTwoPowEquivVec n).injective
          (by rw [hLc, finTwoPowEquivVec_affineToPerm])⟩).symm

private lemma s8_kevinsPizzaCosets_card : (kevinsPizzaCosets 3).card = 5040 := by
  let H := ranaSubgroup 3
  have hHcard : Nat.card H = 8 := by
    have heq : (Fin 8 ≃ H) := Equiv.ofBijective
      (fun v ↦ ⟨xorPerm (n := 3) v, ⟨v, rfl⟩⟩)
      ⟨fun u v h ↦ Fin.ext (by
        have h0 := congrArg (fun x ↦ (x.1 0).val) h
        change (xorPerm (n := 3) u 0).val = (xorPerm (n := 3) v 0).val at h0
        rw [xorPerm_apply_val, xorPerm_apply_val,
          show (0 : Fin (2 ^ 3)).val = 0 from rfl, Nat.zero_xor, Nat.zero_xor] at h0
        exact h0),
       fun ⟨σ, hσ⟩ ↦ by rcases (mem_ranaSubgroup_iff _).mp hσ with ⟨v, rfl⟩; exact ⟨v, rfl⟩⟩
    rw [← Nat.card_congr heq, Nat.card_eq_fintype_card, Fintype.card_fin]
  have hQcard : Nat.card (Equiv.Perm (Fin (2 ^ 3)) ⧸ H) = (kevinsPizzaCosets 3).card := by
    let f : (Equiv.Perm (Fin (2 ^ 3)) ⧸ H) → kevinsPizzaCosets 3 :=
      Quotient.lift (fun g ↦ ⟨rightCosetSet H g⁻¹, (mem_kevinsPizzaCosets_iff _).mpr ⟨g⁻¹, rfl⟩⟩)
        fun g₁ g₂ hq ↦ Subtype.ext (rightCosetSet_eq_of_mem H
          ((mem_rightCosetSet_iff H g₂⁻¹ g₁⁻¹).mpr
            ⟨g₁⁻¹ * g₂, QuotientGroup.leftRel_apply.mp hq, by group⟩)).symm
    have hqeq : (Equiv.Perm (Fin (2 ^ 3)) ⧸ H) ≃ kevinsPizzaCosets 3 := Equiv.ofBijective f
      ⟨Quotient.ind₂ fun g₁ g₂ h ↦ Quotient.sound <| QuotientGroup.leftRel_apply.mpr <| by
        have heq : rightCosetSet H g₁⁻¹ = rightCosetSet H g₂⁻¹ := Subtype.ext_iff.mp h
        have hm : g₁⁻¹ ∈ rightCosetSet H g₂⁻¹ := heq ▸
          (mem_rightCosetSet_iff H g₁⁻¹ g₁⁻¹).mpr ⟨1, H.one_mem, one_mul _⟩
        rcases (mem_rightCosetSet_iff H g₂⁻¹ g₁⁻¹).mp hm with ⟨k, hk, hkEq⟩
        rwa [show g₁⁻¹ * g₂ = k by rw [← hkEq]; group],
       fun ⟨KP, hKP⟩ ↦ by
        rcases (mem_kevinsPizzaCosets_iff (n := 3) KP).mp hKP with ⟨g, rfl⟩
        exact ⟨QuotientGroup.mk g⁻¹, Subtype.ext (by
          change rightCosetSet H (g⁻¹)⁻¹ = rightCosetSet H g; rw [inv_inv])⟩⟩
    rw [Nat.card_congr hqeq, Nat.card_eq_fintype_card, Fintype.card_coe]
  have hmul := Subgroup.index_mul_card H
  change Nat.card (Equiv.Perm (Fin (2 ^ 3)) ⧸ H) * Nat.card H = _ at hmul
  rw [hQcard, hHcard, Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin] at hmul
  have hfact8 : (2 ^ 3).factorial = 5040 * 8 := by decide
  exact Nat.eq_of_mul_eq_mul_right (by omega) (hmul.trans hfact8)

private lemma s8_gl3_card :
    Nat.card ((Fin 3 → ZMod 2) ≃ₗ[ZMod 2] (Fin 3 → ZMod 2)) = 168 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let eGL := (Matrix.GeneralLinearGroup.toLin.trans
    (LinearMap.GeneralLinearGroup.generalLinearEquiv (ZMod 2) (Fin 3 → ZMod 2))).toEquiv
  rw [← Nat.card_congr eGL, Matrix.card_GL_field, ZMod.card, Fin.prod_univ_succ,
    Fin.prod_univ_two]
  norm_num

private lemma s8_rana_conj_card
    (hIdx30 : (Subgroup.normalizer (ranaSubgroup 3 : Set (Equiv.Perm (Fin 8)))).index = 30) :
    Nat.card {K : Subgroup (Equiv.Perm (Fin 8)) //
      ∃ g : Equiv.Perm (Fin 8), K = (ranaSubgroup 3).map (MulAut.conj g).toMonoidHom} = 30 := by
  let N := Subgroup.normalizer (ranaSubgroup 3 : Set (Equiv.Perm (Fin 8)))
  have hfix (g : Equiv.Perm (Fin 8)) :
      (ranaSubgroup 3).map (MulAut.conj g).toMonoidHom = ranaSubgroup 3 ↔ g ∈ N := by
    rw [Subgroup.mem_normalizer_iff]
    refine ⟨fun hEq h ↦ ⟨fun hh ↦ hEq ▸ Subgroup.mem_map.mpr ⟨h, hh, rfl⟩, fun hh ↦ ?_⟩,
      fun hN ↦ Subgroup.ext fun x ↦ ?_⟩
    · rcases Subgroup.mem_map.mp (hEq.symm ▸ hh) with ⟨k, hk, hkEq⟩
      exact (MulAut.conj g).injective hkEq ▸ hk
    · simp only [Subgroup.mem_map, MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
      exact ⟨fun ⟨h, hh, hx⟩ ↦ hx ▸ (hN h).mp hh, fun hx ↦ ⟨g⁻¹ * x * g, (hN _).mpr
        (by rwa [show g * (g⁻¹ * x * g) * g⁻¹ = x by group]), by group⟩⟩
  have hrel (g₁ g₂ : Equiv.Perm (Fin 8)) :
      (ranaSubgroup 3).map (MulAut.conj g₁).toMonoidHom =
        (ranaSubgroup 3).map (MulAut.conj g₂).toMonoidHom ↔ g₁⁻¹ * g₂ ∈ N := by
    have hcomp : (ranaSubgroup 3).map (MulAut.conj g₂).toMonoidHom =
        ((ranaSubgroup 3).map (MulAut.conj (g₁⁻¹ * g₂)).toMonoidHom).map
          (MulAut.conj g₁).toMonoidHom := by
      ext x; simp only [Subgroup.mem_map, MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
      exact ⟨fun ⟨h, hh, hx⟩ ↦ ⟨(g₁⁻¹ * g₂) * h * (g₁⁻¹ * g₂)⁻¹, ⟨h, hh, rfl⟩,
          by rw [← hx]; group⟩, fun ⟨_, ⟨h, hh, rfl⟩, hx⟩ ↦ ⟨h, hh, by rw [← hx]; group⟩⟩
    rw [← hfix (g₁⁻¹ * g₂), hcomp, (Subgroup.map_injective (MulAut.conj g₁).injective).eq_iff,
      eq_comm]
  refine (Nat.card_congr (Equiv.ofBijective
    (Quotient.lift (fun g ↦ (⟨(ranaSubgroup 3).map (MulAut.conj g).toMonoidHom, g, rfl⟩ :
        {K : Subgroup (Equiv.Perm (Fin 8)) // ∃ g : Equiv.Perm (Fin 8),
          K = (ranaSubgroup 3).map (MulAut.conj g).toMonoidHom}))
      fun g₁ g₂ hq ↦ Subtype.ext ((hrel g₁ g₂).mpr (QuotientGroup.leftRel_apply.mp hq)))
    ⟨Quotient.ind₂ fun g₁ g₂ h ↦ Quotient.sound
        (QuotientGroup.leftRel_apply.mpr ((hrel g₁ g₂).mp (Subtype.ext_iff.mp h))),
     fun ⟨_, g, rfl⟩ ↦ ⟨QuotientGroup.mk g, rfl⟩⟩)).symm.trans hIdx30

/-- Exact counts in `Equiv.Perm (Fin 8)`: `5040` total Kevin's Pizza cosets, `168` ab-normal
cosets, `1344` normalizer elements, index `30`, and `30` conjugates of `ranaSubgroup 3`. -/
theorem s8_abnormalCoset_and_normalizer_counts :
    (kevinsPizzaCosets 3).card = 5040 ∧
    Nat.card ((Fin 3 → ZMod 2) ≃ₗ[ZMod 2] (Fin 3 → ZMod 2)) = 168 ∧
    Nat.card {KP : Finset (Equiv.Perm (Fin 8)) // IsAbnormalCoset (ranaSubgroup 3) KP} = 168 ∧
    ((kevinsPizzaCosets 3).filter (IsAbnormalCoset (ranaSubgroup 3))).card = 168 ∧
    Nat.card (Subgroup.normalizer (ranaSubgroup 3 : Set (Equiv.Perm (Fin 8)))) = 1344 ∧
    (Subgroup.normalizer (ranaSubgroup 3 : Set (Equiv.Perm (Fin 8)))).index = 30 ∧
    Nat.card {K : Subgroup (Equiv.Perm (Fin 8)) //
      ∃ g : Equiv.Perm (Fin 8), K = (ranaSubgroup 3).map (MulAut.conj g).toMonoidHom} = 30 := by
  have h5040 := s8_kevinsPizzaCosets_card
  have hGL := s8_gl3_card
  have hNorm1344 :
      Nat.card (Subgroup.normalizer (ranaSubgroup 3 : Set (Equiv.Perm (Fin 8)))) = 1344 := by
    refine (Nat.card_congr (ranaNormalizerEquivAffine 3)).trans ?_
    rw [Nat.card_prod, hGL, Nat.card_eq_fintype_card, Fintype.card_fun, ZMod.card,
      Fintype.card_fin]; norm_num
  have hIdx30 :
      (Subgroup.normalizer (ranaSubgroup 3 : Set (Equiv.Perm (Fin 8)))).index = 30 := by
    have hmul := Subgroup.index_mul_card
      (Subgroup.normalizer (ranaSubgroup 3 : Set (Equiv.Perm (Fin 8))))
    rw [hNorm1344, Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin] at hmul
    have hfact8 : (8 : ℕ).factorial = 30 * 1344 := by norm_num [Nat.factorial]
    exact Nat.eq_of_mul_eq_mul_right (by norm_num) (hmul.trans hfact8)
  have hAb168 := (Nat.card_congr (abnormalCosetEquivLinearEquiv 3)).trans hGL
  have hFilter168 :
      ((kevinsPizzaCosets 3).filter (IsAbnormalCoset (ranaSubgroup 3))).card = 168 := by
    let S := (kevinsPizzaCosets 3).filter (IsAbnormalCoset (ranaSubgroup 3))
    let hmem (x : {KP : Finset (Equiv.Perm (Fin 8)) // IsAbnormalCoset (ranaSubgroup 3) KP}) :
        x.1 ∈ S := by
      rw [Finset.mem_filter, mem_kevinsPizzaCosets_iff]
      rcases ((isAbnormalCoset_iff _ _).mp x.2).1 with ⟨g₀, hg₀⟩; exact ⟨⟨g₀, hg₀.symm⟩, x.2⟩
    have hc := Nat.card_congr (⟨fun x : S ↦ ⟨x.1, (Finset.mem_filter.mp x.2).2⟩,
      fun x ↦ ⟨x.1, hmem x⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩ :
        S ≃ {KP : Finset (Equiv.Perm (Fin 8)) // IsAbnormalCoset (ranaSubgroup 3) KP})
    rw [Nat.card_eq_fintype_card, Fintype.card_coe] at hc; exact hc.trans hAb168
  exact ⟨h5040, hGL, hAb168, hFilter168, hNorm1344, hIdx30, s8_rana_conj_card hIdx30⟩

/-- Heaviest `bkWeight` representative `<18726345>` (`![0, 7, 6, 1, 5, 2, 3, 4]`) among all 168
ab-normal coset lightest-weight representatives in `Equiv.Perm (Fin 8)`. -/
def table5MaxRep : Equiv.Perm (Fin 8) := p8 0 7 6 1 5 2 3 4

private lemma fixZero_normalizer_lt_max_bkWeight {g : Equiv.Perm (Fin 8)}
    (hgN : g ∈ Subgroup.normalizer (ranaSubgroup 3 : Set (Equiv.Perm (Fin 8))))
    (hg0 : g 0 = 0) (hne : g ≠ table5MaxRep) : bkWeight g < bkWeight table5MaxRep := by
  have hxor (u v : Fin 8) : g (xorPerm (n := 3) v u) = xorPerm (n := 3) (g v) (g u) :=
    normalizer_xor_apply hgN hg0 v u
  by_cases h1 : g 1 = 7
  · by_cases h2 : g 2 = 6
    · have hg3 : g 3 = 1 := by
        rw [show (3 : Fin 8) = xorPerm (n := 3) 2 1 by decide, hxor, h1, h2]; decide
      by_cases h4 : g 4 = 5
      · have hg5 : g 5 = 2 := by
          rw [show (5 : Fin 8) = xorPerm (n := 3) 4 1 by decide, hxor, h1, h4]; decide
        have hg6 : g 6 = 3 := by
          rw [show (6 : Fin 8) = xorPerm (n := 3) 4 2 by decide, hxor, h2, h4]; decide
        have hg7 : g 7 = 4 := by
          rw [show (7 : Fin 8) = xorPerm (n := 3) 4 3 by decide, hxor, hg3, h4]; decide
        exact absurd (Equiv.ext fun i ↦ by fin_cases i <;> assumption) hne
      · have hg4 : g 4 < table5MaxRep 4 := Fin.lt_def.mpr <| by
          have := Fin.val_ne_of_ne h4
          have := Fin.val_ne_of_ne (h2 ▸ g.injective.ne (by decide : (4 : Fin 8) ≠ 2))
          have := Fin.val_ne_of_ne (h1 ▸ g.injective.ne (by decide : (4 : Fin 8) ≠ 1))
          change (g 4).val < 5; omega
        refine bkWeight_lt_of_first_diff 4 (fun i hi ↦ ?_) hg4
        fin_cases i <;>
          first | exact hg0 | exact h1 | exact h2 | exact hg3 | exact absurd hi (by decide)
    · have hg2 : g 2 < table5MaxRep 2 := Fin.lt_def.mpr <| by
        have := Fin.val_ne_of_ne h2
        have := Fin.val_ne_of_ne (h1 ▸ g.injective.ne (by decide : (2 : Fin 8) ≠ 1))
        change (g 2).val < 6; omega
      refine bkWeight_lt_of_first_diff 2 (fun i hi ↦ ?_) hg2
      fin_cases i <;> first | exact hg0 | exact h1 | exact absurd hi (by decide)
  · have hg1 : g 1 < table5MaxRep 1 := Fin.lt_def.mpr <| by
      have := Fin.val_ne_of_ne h1; change (g 1).val < 7; omega
    refine bkWeight_lt_of_first_diff 1 (fun i hi ↦ ?_) hg1
    fin_cases i <;> first | exact hg0 | exact absurd hi (by decide)

/-- Extremal representatives of the 168 eight-color ab-normal cosets (`1` and `table5MaxRep`,
matching Rows 1 and 168 of Table 5). -/
theorem table5_min_max_bkWeight_representatives :
    IsAbnormalCoset (ranaSubgroup 3) (rightCosetSet (ranaSubgroup 3) 1) ∧
    IsAbnormalCoset (ranaSubgroup 3) (rightCosetSet (ranaSubgroup 3) table5MaxRep) ∧
    table5MaxRep 0 = 0 ∧
    (xorPerm (n := 3) 0 * table5MaxRep = mkPerm8 ![0,7,6,1,5,2,3,4] (by decide) ∧
     xorPerm (n := 3) 1 * table5MaxRep = mkPerm8 ![1,6,7,0,4,3,2,5] (by decide) ∧
     xorPerm (n := 3) 2 * table5MaxRep = mkPerm8 ![2,5,4,3,7,0,1,6] (by decide) ∧
     xorPerm (n := 3) 3 * table5MaxRep = mkPerm8 ![3,4,5,2,6,1,0,7] (by decide) ∧
     xorPerm (n := 3) 4 * table5MaxRep = mkPerm8 ![4,3,2,5,1,6,7,0] (by decide) ∧
     xorPerm (n := 3) 5 * table5MaxRep = mkPerm8 ![5,2,3,4,0,7,6,1] (by decide) ∧
     xorPerm (n := 3) 6 * table5MaxRep = mkPerm8 ![6,1,0,7,3,4,5,2] (by decide) ∧
     xorPerm (n := 3) 7 * table5MaxRep = mkPerm8 ![7,0,1,6,2,5,4,3] (by decide)) ∧
    ∀ KP : Finset (Equiv.Perm (Fin 8)), IsAbnormalCoset (ranaSubgroup 3) KP →
      ∀ g ∈ KP, g 0 = 0 →
        (bkWeight (1 : Equiv.Perm (Fin 8)) ≤ bkWeight g ∧
          (bkWeight g ≤ bkWeight (1 : Equiv.Perm (Fin 8)) → g = 1)) ∧
        (bkWeight g ≤ bkWeight table5MaxRep ∧
          (bkWeight table5MaxRep ≤ bkWeight g → g = table5MaxRep)) := by
  have hMaxNorm : table5MaxRep ∈
      Subgroup.normalizer (ranaSubgroup 3 : Set (Equiv.Perm (Fin 8))) :=
    mem_normalizer_rana_of_conj (n := 3) table5MaxRep fun v ↦
      ⟨table5MaxRep v, by revert v; decide⟩
  have h1 := isAbnormalCoset_rightCosetSet_iff (ranaSubgroup 3) 1
  have hM := isAbnormalCoset_rightCosetSet_iff (ranaSubgroup 3) table5MaxRep
  refine ⟨h1.1.mpr (h1.2.mpr (Subgroup.normalizer _).one_mem),
    hM.1.mpr (hM.2.mpr hMaxNorm), by decide, by decide, fun KP hKP g hgKP hg0 ↦ ?_⟩
  have hKP_eq : KP = rightCosetSet (ranaSubgroup 3) g := by
    rcases ((isAbnormalCoset_iff _ _).mp hKP).1 with ⟨σ, rfl⟩
    exact rightCosetSet_eq_of_mem (ranaSubgroup 3) hgKP
  have hgN : g ∈ Subgroup.normalizer (ranaSubgroup 3 : Set (Equiv.Perm (Fin 8))) := by
    rw [hKP_eq] at hKP; exact (isAbnormalCoset_rightCosetSet_iff (ranaSubgroup 3) g).2.mp
      ((isAbnormalCoset_rightCosetSet_iff (ranaSubgroup 3) g).1.mp hKP)
  have hmin (hne : g ≠ 1) : bkWeight (1 : Equiv.Perm (Fin 8)) < bkWeight g := by
    let S := (Finset.univ : Finset (Fin 8)).filter (fun i ↦ g i ≠ i)
    have hSne : S.Nonempty := by_contra fun hE ↦ hne (Equiv.ext fun i ↦ by_contra fun hi ↦
      hE ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩)
    have hprev (i : Fin 8) (hik : i < S.min' hSne) : (1 : Equiv.Perm (Fin 8)) i = g i := by
      have hinot : i ∉ S := fun hiS ↦ not_le_of_gt hik (Finset.min'_le S i hiS)
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hinot
      exact hinot.symm
    refine bkWeight_lt_of_first_diff (S.min' hSne) hprev (by
      change S.min' hSne < g (S.min' hSne); by_contra! hle
      rcases lt_or_eq_of_le hle with hlt' | heq'
      · exact absurd (g.injective (hprev (g (S.min' hSne)) hlt').symm) (ne_of_lt hlt')
      · exact (Finset.mem_filter.mp (Finset.min'_mem S hSne)).2 heq')
  refine ⟨⟨?_, fun hle ↦ by_contra fun hne ↦ not_lt_of_ge hle (hmin hne)⟩,
    ⟨?_, fun hle ↦ by_contra fun hne ↦
      not_lt_of_ge hle (fixZero_normalizer_lt_max_bkWeight hgN hg0 hne)⟩⟩
  · by_cases h : g = 1 <;> [rw [h]; exact le_of_lt (hmin h)]
  · by_cases h : g = table5MaxRep <;>
      [rw [h]; exact le_of_lt (fixZero_normalizer_lt_max_bkWeight hgN hg0 h)]

private abbrev prod24 : Fin 2 × Fin 4 ≃ Fin 8 := @finProdFinEquiv 2 4

private lemma xorPerm3_prod24 (b a : Fin 2) (u k : Fin 4) :
    xorPerm (n := 3) (prod24 (b, u)) (prod24 (a, k)) =
      prod24 (xorPerm (n := 1) b a, xorPerm (n := 2) u k) := by revert b a u k; decide

private lemma concatPermDiag_prod24 (σ τ : Equiv.Perm (Fin 4)) (a : Fin 2) (k : Fin 4) :
    concatPermDiag σ τ (prod24 (a, k)) = prod24 (a, if a = 0 then σ k else τ k) :=
  concatPermDiag_apply σ τ a k

/-- Block-diagonal decomposability criterion: `concatPermDiag σ τ` generates an ab-normal coset
in $S_8$ iff `σ` and `τ` lie in the same `ranaSubgroup 2` coset in $S_4$. -/
theorem isAbnormalCoset_concatPermDiag_iff (σ τ : Equiv.Perm (Fin 4)) :
    IsAbnormalCoset (ranaSubgroup 3) (rightCosetSet (ranaSubgroup 3) (concatPermDiag σ τ)) ↔
      rightCosetSet (ranaSubgroup 2) σ = rightCosetSet (ranaSubgroup 2) τ := by
  have hiff := isAbnormalCoset_rightCosetSet_iff (ranaSubgroup 3) (concatPermDiag σ τ)
  rw [hiff.1, hiff.2]; constructor
  · intro hN
    rcases (Subgroup.mem_normalizer_iff.mp hN _).mp ⟨prod24 (1, 0), rfl⟩ with ⟨w, hw⟩
    obtain ⟨⟨b, u⟩, rfl⟩ := prod24.surjective w
    have hm := eq_mul_inv_iff_mul_eq.mp hw
    have hx10 : xorPerm (n := 1) 1 0 = 1 := by decide
    have hstep (k : Fin 4) : xorPerm (n := 1) b 0 = 1 ∧ xorPerm (n := 2) u (σ k) = τ k := by
      have hk := congrArg (fun π : Equiv.Perm (Fin 8) ↦ π (prod24 (0, k))) hm
      rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, concatPermDiag_prod24, xorPerm3_prod24,
        xorPerm3_prod24, concatPermDiag_prod24] at hk
      simp only [↓reduceIte, hx10, one_ne_zero, xorPerm_zero, Equiv.Perm.one_apply] at hk
      exact (prod24.injective.eq_iff.trans Prod.ext_iff).mp hk
    have hb : b = 1 := by fin_cases b <;> [exact absurd (hstep 0).1 (by decide); rfl]
    subst hb; rw [show τ = xorPerm (n := 2) u * σ from Equiv.ext fun k ↦ (hstep k).2.symm]
    exact rightCosetSet_eq_of_mem (ranaSubgroup 2)
      ((mem_rightCosetSet_iff (ranaSubgroup 2) σ (xorPerm (n := 2) u * σ)).mpr
        ⟨xorPerm (n := 2) u, (mem_ranaSubgroup_iff _).mpr ⟨u, rfl⟩, rfl⟩)
  · intro hEq
    have hm : τ ∈ rightCosetSet (ranaSubgroup 2) σ := hEq ▸
      (mem_rightCosetSet_iff (ranaSubgroup 2) τ τ).mpr ⟨1, (ranaSubgroup 2).one_mem, one_mul τ⟩
    rcases (mem_rightCosetSet_iff (ranaSubgroup 2) σ τ).mp hm with ⟨_, ⟨c, rfl⟩, rfl⟩
    refine mem_normalizer_rana_of_conj _ fun v ↦ ?_
    obtain ⟨⟨b, u⟩, rfl⟩ := prod24.surjective v
    rcases normal_ranaSubgroup_two.conj_mem (xorPerm (n := 2) u) ⟨u, rfl⟩ σ with ⟨w, hw⟩
    refine ⟨prod24 (b, if b = 0 then w else xorPerm (n := 2) c w), eq_mul_inv_iff_mul_eq.mpr ?_⟩
    refine Equiv.ext fun x ↦ ?_; obtain ⟨⟨a, k⟩, rfl⟩ := prod24.surjective x
    have h2 : ∀ y : Fin 2, y = 0 ∨ y = 1 := by decide
    have hx10 : xorPerm (n := 1) 1 0 = 1 := by decide
    have hx11 : xorPerm (n := 1) 1 1 = 0 := by decide
    have hc : ∀ x y z : Fin 4, xorPerm (n := 2) (xorPerm (n := 2) x y) z =
        xorPerm (n := 2) x (xorPerm (n := 2) y z) := by decide
    have hc2 : ∀ x z : Fin 4, xorPerm (n := 2) x (xorPerm (n := 2) x z) = z := by decide
    have hcomm : ∀ x y z : Fin 4, xorPerm (n := 2) x (xorPerm (n := 2) y z) =
        xorPerm (n := 2) y (xorPerm (n := 2) x z) := by decide
    have hwk : σ (xorPerm (n := 2) u k) = xorPerm (n := 2) w (σ k) := by
      simpa [Equiv.Perm.mul_apply] using congrArg (fun π : Equiv.Perm (Fin 4) ↦ π (σ k)) hw.symm
    rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, concatPermDiag_prod24, xorPerm3_prod24,
      xorPerm3_prod24, concatPermDiag_prod24, prod24.injective.eq_iff, Prod.ext_iff]
    rcases h2 b with rfl | rfl <;> rcases h2 a with rfl | rfl <;>
      simp only [hx10, hx11, ↓reduceIte, one_ne_zero, xorPerm_zero, Equiv.Perm.one_apply,
        Equiv.Perm.mul_apply, hwk, hc, true_and]
    · exact hcomm w c (σ k)
    · rw [hcomm w c (σ k), hc2]

/-- Among the $6 \times 6 = 36$ pairs of 4D $\mathcal{N}=1$ representatives `s4PizzaRep`,
`concatPermDiag (s4PizzaRep r₁) (s4PizzaRep r₂)` generates an ab-normal coset iff `r₁ = r₂`. -/
theorem table5_decomposable_pairings :
    (∀ r₁ r₂ : Fin 6,
      IsAbnormalCoset (ranaSubgroup 3)
        (rightCosetSet (ranaSubgroup 3) (concatPermDiag (s4PizzaRep r₁) (s4PizzaRep r₂))) ↔
        r₁ = r₂) ∧
    ((Finset.univ : Finset (Fin 6 × Fin 6)).filter (fun p ↦ p.1 = p.2)).card = 6 ∧
    ((Finset.univ : Finset (Fin 6 × Fin 6)).filter (fun p ↦ p.1 ≠ p.2)).card = 30 := by
  refine ⟨fun r₁ r₂ ↦ ?_, by decide, by decide⟩
  rw [isAbnormalCoset_concatPermDiag_iff]; revert r₁ r₂; decide

end Papers.arxiv_2304_09830
