module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Renan F. F. da Silva, Rafael C. S.
   Schouery, "Solving Cutting Stock Problems via an Extended Ryan-Foster Branching Scheme and
   Fast Column Generation", arXiv:2308.03595, https://arxiv.org/abs/2308.03595. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2308_03595.Defs
public import PaperLib.Optimization.Scheduling.UniformMachine
public import PaperLib.Optimization.Scheduling.ParallelBatch
public import Mathlib.Basic.Real.Basic

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.List.Sort
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Application: Identical Parallel Machines Scheduling (P_m || C_max)
Section 8.2 (`article.tex:550-562`) and Appendix E (`app::IPMS`, `alg::binarysearch`,
`article.tex:962-1005`) of `arXiv:2308.03595` under standard Lean axioms.

## Main declarations
- `ipmsMakespan`, `ipmsOptMakespan`, `ipms_grouped_le_iff_scf`, `ipms_le_iff_exists_csp`.
- `ipmsLB`, `ipmsGroupedLB`, `ipmsLB_le_optMakespan`, `ipmsGroupedLB_eq_ipmsLB`.
- `lptAssign`, `lptMakespan_le_graham` (`4/3 - 1/(3m)`), `lptMakespan_le_four_thirds`.
- `ipmsBinarySearch` (`alg::binarysearch`, repairing `2^P` -> `2^p` typo at line 980),
  `ipmsBinarySearch_eq_min`, `ipmsBinarySearch_false_eq_binarySearchMin`,
  `ipmsBinarySearch_exact_optimal`.
-/

public section
namespace Papers.arxiv_2308_03595

/-! ### Identical Parallel Machines Scheduling (`article.tex:550-562`, `app::IPMS`) -/
section IPMS

/-- Makespan of schedule `φ : J → Fin m` via `Scheduling.uniformMakespan (fun _ ↦ 1)`. -/
noncomputable def ipmsMakespan {m : ℕ} [NeZero m] {J : Type*} [Fintype J]
    (s : J → ℕ) (φ : J → Fin m) : ℝ :=
  Scheduling.uniformMakespan (fun _ : Fin m ↦ (1 : ℝ)) (fun j ↦ (s j : ℝ)) φ
/-- Optimal makespan for `P_m || C_max`, bridged to `Scheduling.optimalUniformMakespan`. -/
noncomputable def ipmsOptMakespan (m : ℕ) [NeZero m] {J : Type*} [Fintype J] (s : J → ℕ) : ℝ :=
  Scheduling.optimalUniformMakespan (fun _ : Fin m ↦ (1 : ℝ)) (fun j ↦ (s j : ℝ))
/-- Natural-number load of machine `i : Fin m` under schedule `φ`. -/
def ipmsNatLoad {m : ℕ} {J : Type*} [Fintype J] (s : J → ℕ) (φ : J → Fin m) (i : Fin m) : ℕ :=
  ∑ j ∈ Finset.univ.filter (fun j ↦ φ j = i), s j
/-- Natural-number makespan of schedule `φ` on `Fin m`. -/
def ipmsNatMakespan {m : ℕ} [NeZero m] {J : Type*} [Fintype J]
    (s : J → ℕ) (φ : J → Fin m) : ℕ := Finset.univ.sup' Finset.univ_nonempty (ipmsNatLoad s φ)

private lemma ipmsNatLoad_cast {m : ℕ} {J : Type*} [Fintype J]
    (s : J → ℕ) (φ : J → Fin m) (i : Fin m) : (ipmsNatLoad s φ i : ℝ) =
      Scheduling.uniformMachineLoad (fun _ : Fin m ↦ (1 : ℝ)) (fun j ↦ (s j : ℝ)) φ i := by
  rw [ipmsNatLoad, Scheduling.uniformMachineLoad_eq_filter, div_one]; push_cast; rfl

theorem ipmsNatMakespan_cast {m : ℕ} [NeZero m] {J : Type*} [Fintype J]
    (s : J → ℕ) (φ : J → Fin m) : (ipmsNatMakespan s φ : ℝ) = ipmsMakespan s φ := by
  rw [ipmsMakespan, ipmsNatMakespan]; refine le_antisymm ?_ ?_
  · obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (ipmsNatLoad s φ)
    exact hi ▸ (ipmsNatLoad_cast s φ i).symm ▸
      Scheduling.uniformMachineLoad_le_uniformMakespan _ _ _ i
  · rw [Scheduling.uniformMakespan_le_iff]; intro i; rw [← ipmsNatLoad_cast]
    exact Nat.cast_le.mpr (Finset.le_sup' (ipmsNatLoad s φ) (Finset.mem_univ i))

theorem ipmsMakespan_le_nat_iff {m : ℕ} [NeZero m] {J : Type*} [Fintype J]
    {s : J → ℕ} {φ : J → Fin m} {W : ℕ} :
    ipmsMakespan s φ ≤ (W : ℝ) ↔ ∀ i : Fin m, ipmsNatLoad s φ i ≤ W := by
  rw [← ipmsNatMakespan_cast, Nat.cast_le, ipmsNatMakespan, Finset.sup'_le_iff]
  exact ⟨fun h i ↦ h i (Finset.mem_univ i), fun h i _ ↦ h i⟩

/-- For integer processing times, `ipmsOptMakespan` is an exact natural number. -/
theorem exists_nat_eq_ipmsOptMakespan (m : ℕ) [NeZero m] {J : Type*} [Fintype J] (s : J → ℕ) :
    ∃ C : ℕ, (C : ℝ) = ipmsOptMakespan m s := by
  obtain ⟨φ, hφ⟩ := Scheduling.exists_uniformMakespan_eq_optimalUniformMakespan
    (fun _ : Fin m ↦ (1 : ℝ)) (fun j ↦ (s j : ℝ))
  exact ⟨ipmsNatMakespan s φ, (ipmsNatMakespan_cast s φ).trans hφ⟩

/-- CSP instance corresponding to `P_m || C_max` with jobs `J`, times `s`, and capacity `W`. -/
def ipmsCspInstance {J : Type*} (s : J → ℕ) (W : ℕ)
    (hs : ∀ j, 0 < s j) (hW : 0 < W) (hle : ∀ j, s j ≤ W) : CspInstance J :=
  ⟨W, s, fun _ ↦ 1, hW, hs, hle⟩

private def assignBucket : List ℕ → ℕ → ℕ
  | [], _ => 0 | c :: cs, t => if t < c then 0 else 1 + assignBucket cs (t - c)
private lemma assignBucket_lt : ∀ (L : List ℕ) (t : ℕ), t < L.sum → assignBucket L t < L.length
  | [], _, h => by simp at h
  | c :: cs, t, h => by
    rw [assignBucket]; split_ifs with ht
    · simp
    · simp only [List.sum_cons] at h; have := assignBucket_lt cs (t - c) (by omega); simp; omega
private lemma assignBucket_card_le : ∀ (L : List ℕ) (n k : ℕ) (hk : k < L.length),
    ((Finset.range n).filter fun t ↦ assignBucket L t = k).card ≤ L[k]
  | [], _, k, hk => by simp at hk
  | c :: cs, n, 0, _ => by
    refine (Finset.card_le_card fun t ht ↦ ?_).trans_eq (Finset.card_range c)
    have hmt := (Finset.mem_filter.mp ht).2; rw [assignBucket] at hmt
    by_cases htc : t < c <;> simp only [htc, ↓reduceIte] at hmt <;>
      [exact Finset.mem_range.mpr htc; omega]
  | c :: cs, n, k + 1, hk => by
    let T := ((Finset.range (n - c)).filter fun u ↦ assignBucket cs u = k).image (· + c)
    have hsub : ((Finset.range n).filter fun t ↦ assignBucket (c :: cs) t = k + 1) ⊆ T := by
      intro t ht; rw [Finset.mem_filter, Finset.mem_range] at ht
      have hmt := ht.2; rw [assignBucket] at hmt
      by_cases htc : t < c <;> simp only [htc, ↓reduceIte] at hmt
      · omega
      · exact Finset.mem_image.mpr ⟨t - c, Finset.mem_filter.mpr
          ⟨Finset.mem_range.mpr (by omega), by omega⟩, by omega⟩
    exact (Finset.card_le_card hsub).trans
      (Finset.card_image_le.trans (assignBucket_card_le cs (n - c) k (by simpa using hk)))

/-- **Grouped IPMS–BPP Equivalence (`article.tex:553-554, 963`)**: a schedule on `m` identical
machines for `Σ i, Fin (inst.demand i)` has makespan `≤ inst.capacity` iff there is a feasible
SCF integer solution using at most `m` patterns. -/
theorem ipms_grouped_le_iff_scf {m : ℕ} [NeZero m] {ι : Type*} [Fintype ι]
    (inst : CspInstance ι) :
    (∃ φ : (Σ i : ι, Fin (inst.demand i)) → Fin m,
        ipmsMakespan (fun j ↦ inst.size j.1) φ ≤ (inst.capacity : ℝ)) ↔
      ∃ x : ValidPattern inst (ConflictSpec.empty ι) → ℕ,
        IsScfIntFeasible inst (ConflictSpec.empty ι) ∅ x ∧ scfIntObj x ≤ m := by
  classical
  constructor
  · rintro ⟨φ, hφ⟩; rw [ipmsMakespan_le_nat_iff] at hφ
    let binPat : Fin m → ValidPattern inst (ConflictSpec.empty ι) := fun k ↦
      ⟨⟨fun i ↦ (Finset.univ.filter fun r : Fin (inst.demand i) ↦ φ ⟨i, r⟩ = k).card⟩,
        isValidPattern_iff.mpr ⟨by
          rw [patternWeight_def]
          have hsum : ∑ i : ι, (Finset.univ.filter fun r : Fin (inst.demand i) ↦
              φ ⟨i, r⟩ = k).card * inst.size i =
              ipmsNatLoad (fun j : Σ i, Fin (inst.demand i) ↦ inst.size j.1) φ k := by
            rw [ipmsNatLoad, Finset.sum_filter, Fintype.sum_sigma]
            exact Finset.sum_congr rfl fun i _ ↦ by rw [Finset.card_filter, Finset.sum_mul]; simp
          exact hsum ▸ hφ k, fun i ↦ (Finset.card_filter_le _ _).trans_eq (Fintype.card_fin _),
          fun _ _ _ h ↦ by simp at h, fun _ h ↦ by simp at h⟩⟩
    let x : ValidPattern inst (ConflictSpec.empty ι) → ℕ :=
      fun P ↦ (Finset.univ.filter fun k : Fin m ↦ binPat k = P).card
    refine ⟨x, ?_, ?_⟩
    · rw [isScfIntFeasible_def]; refine ⟨fun i ↦ ?_, fun _ h ↦ absurd h (Finset.notMem_empty _)⟩
      have hswap : ∑ P : ValidPattern inst (ConflictSpec.empty ι), P.1.count i * x P =
          ∑ k : Fin m, (binPat k).1.count i := by
        simp_rw [x, Finset.card_filter, Finset.mul_sum, mul_ite, mul_one, mul_zero]
        rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun k _ ↦ by simp
      have hcard := Finset.card_eq_sum_card_fiberwise (f := fun r : Fin (inst.demand i) ↦ φ ⟨i, r⟩)
        (s := Finset.univ) (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _)
      rw [hswap]; exact (show inst.demand i = ∑ k : Fin m, (binPat k).1.count i by
        simpa using hcard).le
    · rw [scfIntObj_def]; simp_rw [x, Finset.card_filter]; rw [Finset.sum_comm]; simp
  · rintro ⟨x, hx, hobj⟩; rw [isScfIntFeasible_def] at hx
    let pats := Finset.univ.toList.flatMap fun P : ValidPattern inst (ConflictSpec.empty ι) ↦
      List.replicate (x P) P
    have htoList : ∀ f : ValidPattern inst (ConflictSpec.empty ι) → ℕ,
        (Finset.univ.toList.map f).sum = ∑ P, f P := fun f ↦
      (List.sum_toFinset f (Finset.nodup_toList _)).symm.trans (by simp)
    have hlen : pats.length ≤ m := (by
      rw [scfIntObj_def, List.length_flatMap]; simp [htoList] : pats.length = scfIntObj x) ▸ hobj
    have hsum_dem : ∀ i : ι, inst.demand i ≤ (pats.map fun P ↦ P.1.count i).sum := fun i ↦ by
      have hr : ∀ l : List (ValidPattern inst (ConflictSpec.empty ι)),
          ((l.flatMap fun P ↦ List.replicate (x P) P).map fun P ↦ P.1.count i).sum =
            (l.map fun P ↦ P.1.count i * x P).sum := fun l ↦ by
        induction l with | nil => rfl | cons P ps ih => simp [ih, List.sum_replicate, mul_comm]
      exact (hr _ ▸ htoList fun P ↦ P.1.count i * x P) ▸ hx.1 i
    let φ : (Σ i : ι, Fin (inst.demand i)) → Fin m := fun ⟨i, r⟩ ↦
      ⟨assignBucket (pats.map fun P ↦ P.1.count i) r.1,
        (assignBucket_lt _ r.1 (lt_of_lt_of_le r.2 (hsum_dem i))).trans_le (by simpa using hlen)⟩
    refine ⟨φ, ipmsMakespan_le_nat_iff.mpr fun k ↦ ?_⟩
    by_cases hk : k.1 < pats.length
    · let P := pats[k.1]'hk; refine le_trans ?_ (isValidPattern_iff.mp P.2).1
      rw [ipmsNatLoad, Finset.sum_filter, Fintype.sum_sigma, patternWeight_def]
      refine Finset.sum_le_sum fun i _ ↦ ?_; let L := pats.map fun Q ↦ Q.1.count i
      have hcard : (Finset.univ.filter fun r : Fin (inst.demand i) ↦
          assignBucket L r.1 = k.1).card ≤ P.1.count i :=
        (Finset.card_le_card_of_injOn Fin.val (fun r hr ↦ by
          simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, Finset.mem_range,
            true_and] at hr ⊢; exact ⟨r.2, hr⟩) (fun _ _ _ _ h ↦ Fin.ext h)).trans
          ((assignBucket_card_le L (inst.demand i) k.1 (by simpa [L] using hk)).trans_eq
            (by simp [L, P]))
      have hsum_i : ∑ r : Fin (inst.demand i), (if φ ⟨i, r⟩ = k then inst.size i else 0) =
          (Finset.univ.filter fun r : Fin (inst.demand i) ↦
            assignBucket L r.1 = k.1).card * inst.size i := by
        rw [Finset.card_filter, Finset.sum_mul]
        exact Finset.sum_congr rfl fun r _ ↦ by simp [φ, Fin.ext_iff, L]
      exact hsum_i ▸ Nat.mul_le_mul_right _ hcard
    · have hempty : Finset.univ.filter (fun j : Σ i, Fin (inst.demand i) ↦ φ j = k) = ∅ := by
        rw [Finset.filter_eq_empty_iff]; rintro ⟨i, r⟩ _ hfk
        have hlt := assignBucket_lt (pats.map fun Q ↦ Q.1.count i) r.1
          (lt_of_lt_of_le r.2 (hsum_dem i))
        simp only [List.length_map] at hlt; exact hk ((congrArg Fin.val hfk) ▸ hlt)
      simp [ipmsNatLoad, hempty]

/-- **IPMS–BPP Equivalence Theorem (`article.tex:553-554`)**: ungrouped `J` version. -/
theorem ipms_le_iff_exists_csp {m : ℕ} [NeZero m] {J : Type*} [Fintype J]
    {s : J → ℕ} {W : ℕ} (hs : ∀ j, 0 < s j) (hW : 0 < W) :
    (∃ φ : J → Fin m, ipmsMakespan s φ ≤ (W : ℝ)) ↔
      ∃ (hle : ∀ j, s j ≤ W)
        (x : ValidPattern (ipmsCspInstance s W hs hW hle) (ConflictSpec.empty J) → ℕ),
        IsScfIntFeasible (ipmsCspInstance s W hs hW hle) (ConflictSpec.empty J) ∅ x ∧
          scfIntObj x ≤ m := by
  classical
  have hload_one : ∀ (hle : ∀ j, s j ≤ W)
      (ψ : (Σ j : J, Fin ((ipmsCspInstance s W hs hW hle).demand j)) → Fin m) (i : Fin m),
      ipmsNatLoad s (fun j ↦ ψ ⟨j, ⟨0, Nat.zero_lt_one⟩⟩) i =
        ipmsNatLoad (fun k : Σ j : J, Fin ((ipmsCspInstance s W hs hW hle).demand j) ↦
          (ipmsCspInstance s W hs hW hle).size k.1) ψ i := fun hle ψ i ↦ by
    simp only [ipmsNatLoad, Finset.sum_filter, Fintype.sum_sigma]
    exact Finset.sum_congr rfl fun j _ ↦ (Fin.sum_univ_one fun r : Fin 1 ↦
      if ψ ⟨j, r⟩ = i then (ipmsCspInstance s W hs hW hle).size j else 0).symm
  constructor
  · rintro ⟨φ, hφ⟩; have hφ' := ipmsMakespan_le_nat_iff.mp hφ
    have hle : ∀ j, s j ≤ W := fun j ↦ (Finset.single_le_sum
      (s := Finset.univ.filter fun x ↦ φ x = φ j) (f := s) (fun _ _ ↦ Nat.zero_le _)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ j, rfl⟩)).trans (hφ' (φ j))
    exact ⟨hle, (ipms_grouped_le_iff_scf (ipmsCspInstance s W hs hW hle)).mp
      ⟨fun k ↦ φ k.1, ipmsMakespan_le_nat_iff.mpr fun i ↦
        (hload_one hle (fun k ↦ φ k.1) i) ▸ hφ' i⟩⟩
  · rintro ⟨hle, hx⟩
    obtain ⟨ψ, hψ⟩ := (ipms_grouped_le_iff_scf (ipmsCspInstance s W hs hW hle)).mpr hx
    exact ⟨fun j ↦ ψ ⟨j, ⟨0, Nat.zero_lt_one⟩⟩, ipmsMakespan_le_nat_iff.mpr fun i ↦
      (hload_one hle ψ i).symm ▸ ipmsMakespan_le_nat_iff.mp hψ i⟩

/-- Volume + max-job lower bound `max (⌈∑ s_j / m⌉, max_j s_j)` (`article.tex:558, 968`). -/
def ipmsLB (m : ℕ) {J : Type*} [Fintype J] (s : J → ℕ) : ℕ :=
  max ((∑ j : J, s j + m - 1) / m) (Finset.univ.sup s)
/-- Grouped volume + max-job lower bound (`article.tex:968`). -/
def ipmsGroupedLB (m : ℕ) {ι : Type*} [Fintype ι] (w d : ι → ℕ) : ℕ :=
  max ((∑ i : ι, d i * w i + m - 1) / m) (Finset.univ.sup fun i ↦ if 0 < d i then w i else 0)

/-- Equivalence between `ipmsGroupedLB` and `ipmsLB` on expanded jobs `Σ i, Fin (d i)`. -/
theorem ipmsGroupedLB_eq_ipmsLB (m : ℕ) {ι : Type*} [Fintype ι] (w d : ι → ℕ) :
    ipmsGroupedLB m w d = ipmsLB m (fun j : Σ i : ι, Fin (d i) ↦ w j.1) := by
  have hsum : (∑ i : ι, d i * w i) = ∑ j : (Σ i : ι, Fin (d i)), w j.1 := by
    rw [Fintype.sum_sigma]; exact Finset.sum_congr rfl fun i _ ↦ by simp
  have hsup : (Finset.univ.sup fun i : ι ↦ if 0 < d i then w i else 0) =
      Finset.univ.sup (fun j : Σ i : ι, Fin (d i) ↦ w j.1) := by
    refine le_antisymm ?_ ?_
    · rw [Finset.sup_le_iff]; intro i _
      split_ifs with hd
      · exact Finset.le_sup (f := fun j : Σ i : ι, Fin (d i) ↦ w j.1)
          (Finset.mem_univ ⟨i, ⟨0, hd⟩⟩)
      · exact Nat.zero_le _
    · rw [Finset.sup_le_iff]; rintro ⟨i, r⟩ _
      have hd : 0 < d i := Nat.lt_of_le_of_lt (Nat.zero_le _) r.2
      exact (by simp [hd] : w i = if 0 < d i then w i else 0).symm ▸
        Finset.le_sup (f := fun i : ι ↦ if 0 < d i then w i else 0) (Finset.mem_univ i)
  rw [ipmsGroupedLB, ipmsLB, hsum, hsup]

/-- **IPMS Lower Bound (`article.tex:558, 968`)**: `(ipmsLB m s : ℝ) ≤ ipmsOptMakespan m s`. -/
theorem ipmsLB_le_optMakespan (m : ℕ) [NeZero m] {J : Type*} [Fintype J] (s : J → ℕ) :
    (ipmsLB m s : ℝ) ≤ ipmsOptMakespan m s := by
  have hm_pos : 0 < m := Nat.pos_of_neZero m
  obtain ⟨C, hC⟩ := exists_nat_eq_ipmsOptMakespan m s
  rw [← hC, Nat.cast_le, ipmsLB, max_le_iff]; constructor
  · have hwork := Scheduling.sum_div_sum_le_optimalUniformMakespan
      (v := fun _ : Fin m ↦ (1 : ℝ)) (hv := fun _ ↦ one_pos) (fun j ↦ (s j : ℝ))
    rw [← ipmsOptMakespan, ← hC, show (∑ _ : Fin m, (1 : ℝ)) = (m : ℝ) by simp,
      div_le_iff₀ (Nat.cast_pos.mpr hm_pos)] at hwork
    have hnat : ∑ j : J, s j ≤ C * m :=
      Nat.cast_le.mp (by simpa using hwork : ((∑ j : J, s j : ℕ) : ℝ) ≤ ((C * m : ℕ) : ℝ))
    rcases Nat.eq_zero_or_pos (∑ j : J, s j) with h0 | hpos
    · rw [h0, Nat.div_eq_of_lt (by omega)]; exact Nat.zero_le _
    · rw [show ∑ j : J, s j + m - 1 = (∑ j : J, s j - 1) + 1 * m by omega,
        Nat.add_mul_div_right _ _ hm_pos]
      have := (Nat.div_lt_iff_lt_mul hm_pos).mpr (by omega : ∑ j : J, s j - 1 < C * m); omega
  · rw [Finset.sup_le_iff]; intro j _
    have hopt := (Scheduling.le_optimalUniformMakespan_iff (fun _ : Fin m ↦ (1 : ℝ))
      (fun k ↦ (s k : ℝ)) (s j : ℝ)).mpr fun φ ↦ by
        have hl : (s j : ℝ) ≤ Scheduling.uniformMachineLoad
            (fun _ : Fin m ↦ (1 : ℝ)) (fun k ↦ (s k : ℝ)) φ (φ j) := by
          rw [Scheduling.uniformMachineLoad_eq_filter, div_one]
          exact Finset.single_le_sum (fun _ _ ↦ Nat.cast_nonneg _)
            (Finset.mem_filter.mpr ⟨Finset.mem_univ j, rfl⟩)
        exact hl.trans (Scheduling.uniformMachineLoad_le_uniformMakespan _ _ _ _)
    rw [← ipmsOptMakespan, ← hC, Nat.cast_le] at hopt; exact hopt

theorem ipmsGroupedLB_le_optMakespan (m : ℕ) [NeZero m] {ι : Type*} [Fintype ι] (w d : ι → ℕ) :
    (ipmsGroupedLB m w d : ℝ) ≤ ipmsOptMakespan m (fun j : Σ i : ι, Fin (d i) ↦ w j.1) := by
  rw [ipmsGroupedLB_eq_ipmsLB]; exact ipmsLB_le_optMakespan m _

private noncomputable def argMinLoad (m : ℕ) [NeZero m] (loads : Fin m → ℝ) : Fin m :=
  (List.finRange m).foldl (fun best i ↦ if loads i < loads best then i else best) 0
private lemma argMinLoad_le (m : ℕ) [NeZero m] (loads : Fin m → ℝ) (i : Fin m) :
    loads (argMinLoad m loads) ≤ loads i := by
  have hinv : ∀ (L : List (Fin m)) (acc : Fin m),
      (∀ x ∈ L, loads (L.foldl (fun b j ↦ if loads j < loads b then j else b) acc) ≤ loads x) ∧
      loads (L.foldl (fun b j ↦ if loads j < loads b then j else b) acc) ≤ loads acc := by
    intro L; induction L with
    | nil => intro acc; exact ⟨fun _ h ↦ by simp at h, le_rfl⟩
    | cons a rest ih =>
      intro acc; simp only [List.foldl_cons]; set acc' := if loads a < loads acc then a else acc
      obtain ⟨hrest, hacc'⟩ := ih acc'
      have h1 : loads acc' ≤ loads a := by dsimp [acc']; split_ifs <;> linarith
      have h2 : loads acc' ≤ loads acc := by dsimp [acc']; split_ifs <;> linarith
      exact ⟨fun x hx ↦ (List.mem_cons.mp hx).elim (· ▸ hacc'.trans h1) (hrest x), hacc'.trans h2⟩
  exact (hinv (List.finRange m) 0).1 i (List.mem_finRange i)

private noncomputable def greedyAt (m : ℕ) [NeZero m] (w : ℕ → ℝ) :
    ℕ → (Fin m → ℝ) × (ℕ → Fin m)
  | 0 => (fun _ ↦ 0, fun _ ↦ 0)
  | t + 1 => let st := greedyAt m w t; let i0 := argMinLoad m st.1
    (fun i ↦ if i = i0 then st.1 i0 + w t else st.1 i, fun u ↦ if u = t then i0 else st.2 u)
private noncomputable def maxLoad (m : ℕ) [NeZero m] (loads : Fin m → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty loads
private lemma greedyAt_assign_stable (m : ℕ) [NeZero m] (w : ℕ → ℝ) {u k₁ k₂ : ℕ}
    (huk : u < k₁) (hle : k₁ ≤ k₂) : (greedyAt m w k₁).2 u = (greedyAt m w k₂).2 u := by
  induction hle with
  | refl => rfl | @step k₂ hle' ih => simp [greedyAt, Nat.ne_of_lt (lt_of_lt_of_le huk hle'), ih]

private lemma greedyAt_loads_eq (m : ℕ) [NeZero m] (w : ℕ → ℝ) :
    ∀ (k : ℕ) (i : Fin m), (greedyAt m w k).1 i =
      ∑ t ∈ (Finset.range k).filter (fun t ↦ (greedyAt m w k).2 t = i), w t := by
  intro k; induction k with
  | zero => intro i; rw [greedyAt, Finset.range_zero, Finset.filter_empty, Finset.sum_empty]
  | succ k ih =>
    intro i; set i0 := argMinLoad m (greedyAt m w k).1
    have heq : (Finset.range (k + 1)).filter (fun t ↦ (greedyAt m w (k + 1)).2 t = i) =
        if i = i0 then insert k ((Finset.range k).filter fun t ↦ (greedyAt m w k).2 t = i)
        else (Finset.range k).filter (fun t ↦ (greedyAt m w k).2 t = i) := by
      split_ifs with hi <;> ext t <;>
        simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert] <;>
        by_cases htk : t = k
      · subst htk; simp [greedyAt, i0, hi]
      · simp [greedyAt, htk, Nat.le_iff_lt_or_eq]
      · subst htk; simp [greedyAt, i0, hi, eq_comm]
      · simp [greedyAt, htk, Nat.le_iff_lt_or_eq]
    rw [heq]; dsimp only [greedyAt]; split_ifs with hi
    · subst hi; rw [Finset.sum_insert (by simp), ih i0, add_comm]
    · exact ih i

private lemma greedyAt_sum_loads (m : ℕ) [NeZero m] (w : ℕ → ℝ) (k : ℕ) :
    ∑ i : Fin m, (greedyAt m w k).1 i = ∑ t ∈ Finset.range k, w t := by
  induction k with
  | zero => simp [greedyAt]
  | succ k ih =>
    dsimp [greedyAt]; set i0 := argMinLoad m (greedyAt m w k).1
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i0)]
    have hrest : ∑ i ∈ Finset.univ.erase i0,
        (if i = i0 then (greedyAt m w k).1 i0 + w k else (greedyAt m w k).1 i) =
        ∑ i ∈ Finset.univ.erase i0, (greedyAt m w k).1 i :=
      Finset.sum_congr rfl fun i hi ↦ by simp [(Finset.mem_erase.mp hi).1]
    rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h, hrest, Finset.sum_range_succ, ← ih,
      ← Finset.add_sum_erase _ (greedyAt m w k).1 (Finset.mem_univ i0)]; ring

/-- Sorted job list for LPT (`article.tex:558`), in non-increasing order of processing time. -/
noncomputable def lptOrder {J : Type*} [Fintype J] (s : J → ℕ) : List J :=
  Finset.univ.toList.mergeSort (fun a b ↦ decide (s b ≤ s a))
private lemma lptOrder_perm {J : Type*} [Fintype J] (s : J → ℕ) :
    (lptOrder s).Perm Finset.univ.toList := List.mergeSort_perm _ _
private lemma lptOrder_pairwise {J : Type*} [Fintype J] (s : J → ℕ) :
    (lptOrder s).Pairwise (fun a b ↦ s b ≤ s a) := by
  dsimp [lptOrder]
  simpa using List.pairwise_mergeSort (le := fun a b ↦ decide (s b ≤ s a))
    (fun {a b c} h1 h2 ↦ by simp only [decide_eq_true_eq] at h1 h2 ⊢; omega)
    (fun a b ↦ by simp only [Bool.or_eq_true, decide_eq_true_eq]; omega) _

/-- Longest Processing Time (LPT) schedule `φ_LPT : J → Fin m` (`article.tex:558`). -/
noncomputable def lptAssign (m : ℕ) [NeZero m] {J : Type*} [Fintype J] [DecidableEq J]
    (s : J → ℕ) : J → Fin m :=
  let L := lptOrder s
  fun j ↦ (greedyAt m (fun t ↦ if h : t < L.length then (s (L[t]'h) : ℝ) else 0)
    L.length).2 (L.idxOf j)

private lemma ipmsMakespan_lptAssign_eq (m : ℕ) [NeZero m] {J : Type*} [Fintype J] [DecidableEq J]
    (s : J → ℕ) :
    let L := lptOrder s; let w : ℕ → ℝ := fun t ↦ if h : t < L.length then (s (L[t]'h) : ℝ) else 0
    ipmsMakespan s (lptAssign m s) = maxLoad m (greedyAt m w L.length).1 := by
  intro L w; have hnod : L.Nodup := (lptOrder_perm s).nodup_iff.mpr (Finset.nodup_toList _)
  have hmem : ∀ j : J, j ∈ L :=
    fun j ↦ (lptOrder_perm s).mem_iff.mpr (Finset.mem_toList.mpr (Finset.mem_univ j))
  have hload : ∀ i : Fin m, Scheduling.uniformMachineLoad (fun _ : Fin m ↦ (1 : ℝ))
      (fun j ↦ (s j : ℝ)) (lptAssign m s) i = (greedyAt m w L.length).1 i := fun i ↦ by
    rw [Scheduling.uniformMachineLoad_eq_filter, div_one, greedyAt_loads_eq]
    refine Finset.sum_bij (fun j _ ↦ L.idxOf j) (fun j hj ↦ Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (List.idxOf_lt_length_iff.mpr (hmem j)), (Finset.mem_filter.mp hj).2⟩)
      (fun a _ b _ hab ↦ (List.idxOf_inj (hmem a)).mp hab) (fun t ht ↦ by
      rw [Finset.mem_filter, Finset.mem_range] at ht
      exact ⟨L[t]'ht.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        change (greedyAt m w L.length).2 (L.idxOf (L[t]'ht.1)) = i
        rw [List.Nodup.idxOf_getElem hnod t ht.1]; exact ht.2⟩,
        List.Nodup.idxOf_getElem hnod t ht.1⟩)
      fun j _ ↦ by simp [w, List.idxOf_lt_length_iff.mpr (hmem j)]
  refine le_antisymm ?_ ?_
  · rw [ipmsMakespan, Scheduling.uniformMakespan_le_iff, maxLoad]
    exact fun i ↦ (hload i) ▸ Finset.le_sup' _ (Finset.mem_univ i)
  · rw [maxLoad, Finset.sup'_le_iff, ipmsMakespan]
    exact fun i _ ↦ (hload i) ▸ Scheduling.uniformMachineLoad_le_uniformMakespan _ _ _ i

private lemma pigeonhole_alone_le {m : ℕ} {S B1 : Finset ℕ} (hB1 : B1 ⊆ S)
    (φ : ℕ → Fin m) (halone : ∀ u ∈ B1, ∀ v ∈ S, φ u = φ v → u = v)
    (h2 : ∀ i : Fin m, (S.filter fun u ↦ φ u = i).card ≤ 2) : S.card + B1.card ≤ 2 * m := by
  have himg : (B1.image φ).card = B1.card :=
    Finset.card_image_of_injOn fun u hu v hv h ↦ halone u hu v (hB1 hv) h
  have hdisj : ∀ i ∈ B1.image φ, (S \ B1).filter (fun u ↦ φ u = i) = ∅ := fun i hi ↦ by
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hi; rw [Finset.filter_eq_empty_iff]
    exact fun v hv hfv ↦
      (Finset.mem_sdiff.mp hv).2 ((halone u hu v (Finset.mem_sdiff.mp hv).1 hfv.symm) ▸ hu)
  have hsum : (S \ B1).card =
      ∑ i ∈ Finset.univ \ B1.image φ, ((S \ B1).filter fun u ↦ φ u = i).card := by
    have hall := Finset.card_eq_sum_card_fiberwise (f := φ) (s := S \ B1) (t := Finset.univ)
      (fun _ _ ↦ Finset.mem_univ _)
    have h0 : ∑ i ∈ B1.image φ, ((S \ B1).filter fun u ↦ φ u = i).card = 0 :=
      Finset.sum_eq_zero fun i hi ↦ by rw [hdisj i hi, Finset.card_empty]
    rw [hall, ← Finset.sum_sdiff (Finset.subset_univ (B1.image φ)), h0]; omega
  have hbd : (S \ B1).card ≤ 2 * (Finset.univ \ B1.image φ).card := by
    rw [hsum]; calc ∑ i ∈ Finset.univ \ B1.image φ, ((S \ B1).filter fun u ↦ φ u = i).card
        ≤ ∑ _i ∈ Finset.univ \ B1.image φ, 2 := Finset.sum_le_sum fun i _ ↦
          (Finset.card_le_card (Finset.filter_subset_filter _ Finset.sdiff_subset)).trans (h2 i)
      _ = 2 * (Finset.univ \ B1.image φ).card := by simp [mul_comm]
  rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
    himg] at hbd
  have := Finset.card_sdiff_of_subset hB1
  have := himg ▸ (Finset.card_le_univ _).trans_eq (Fintype.card_fin m); omega

private noncomputable def lptCnt (m : ℕ) [NeZero m] (w : ℕ → ℝ) (t : ℕ) (i : Fin m) : ℕ :=
  ((Finset.range t).filter fun u ↦ (greedyAt m w t).2 u = i).card
private lemma lptCnt_succ (m : ℕ) [NeZero m] (w : ℕ → ℝ) (t : ℕ) (i : Fin m) :
    lptCnt m w (t + 1) i =
      lptCnt m w t i + (if i = argMinLoad m (greedyAt m w t).1 then 1 else 0) := by
  set i0 := argMinLoad m (greedyAt m w t).1
  have heq : (Finset.range t).filter (fun u ↦ (greedyAt m w (t + 1)).2 u = i) =
      (Finset.range t).filter (fun u ↦ (greedyAt m w t).2 u = i) :=
    Finset.filter_congr fun u hu ↦ by
      rw [greedyAt_assign_stable m w (Finset.mem_range.mp hu) (Nat.le_succ t)]
  have hlast : (greedyAt m w (t + 1)).2 t = i0 := by dsimp [greedyAt]; simp [i0]
  rw [lptCnt, lptCnt, Finset.range_add_one, Finset.filter_insert, heq, hlast]
  by_cases h : i = i0 <;> simp [h, eq_comm]

private lemma graham_small_case {m : ℕ} [NeZero m] (w : ℕ → ℝ) (k₀ : ℕ)
    (hmono : ∀ a b, b ≤ k₀ → a ≤ b → w b ≤ w a) (Cstar : ℝ) (hC0 : 0 ≤ Cstar)
    (hgt : Cstar / 3 < w k₀) (φopt : ℕ → Fin m)
    (hopt : ∀ i : Fin m, ∑ t ∈ (Finset.range (k₀ + 1)).filter (fun t ↦ φopt t = i), w t ≤ Cstar) :
    maxLoad m (greedyAt m w (k₀ + 1)).1 ≤ Cstar := by
  classical
  have hpt : ∀ t ≤ k₀, Cstar / 3 < w t := fun t ht ↦ lt_of_lt_of_le hgt (hmono t k₀ le_rfl ht)
  have hbound : ∀ t ≤ k₀, w t ≤ Cstar := fun t ht ↦
    (Finset.single_le_sum (s := (Finset.range (k₀ + 1)).filter fun u ↦ φopt u = φopt t)
      (fun u hu ↦ by linarith [hpt u (Nat.lt_succ_iff.mp (Finset.mem_range.mp
        (Finset.mem_filter.mp hu).1))])
      (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le ht), rfl⟩)).trans (hopt _)
  have hopt_card : ∀ t ≤ k₀, ∀ i : Fin m,
      ((Finset.range (t + 1)).filter fun u ↦ φopt u = i).card ≤ 2 := fun t ht i ↦ by
    by_contra h3
    have hge3 : 3 ≤ ((Finset.range (t + 1)).filter fun u ↦ φopt u = i).card := by omega
    have hlt := Finset.sum_lt_sum_of_nonempty
      (Finset.card_pos.mp (Nat.lt_of_lt_of_le (by decide) hge3)) (f := fun _ ↦ Cstar / 3)
      (g := w) fun u hu ↦
        hpt u ((Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hu).1)).trans ht)
    rw [Finset.sum_const, nsmul_eq_mul] at hlt
    have hcardR : (3 : ℝ) ≤ (((Finset.range (t + 1)).filter fun u ↦ φopt u = i).card : ℝ) := by
      exact_mod_cast hge3
    have hsum_le : ∑ u ∈ (Finset.range (t + 1)).filter (fun u ↦ φopt u = i), w u ≤ Cstar :=
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset_filter _
        (Finset.range_mono (Nat.succ_le_succ ht))) fun u hu _ ↦ by
          linarith [hpt u (Nat.lt_succ_iff.mp (Finset.mem_range.mp
            (Finset.mem_filter.mp hu).1))]) |>.trans (hopt i)
    nlinarith
  have hmain : ∀ t ≤ k₀ + 1, maxLoad m (greedyAt m w t).1 ≤ Cstar ∧ (∀ i, lptCnt m w t i ≤ 2) := by
    intro t ht; induction t with
    | zero => exact ⟨by rw [maxLoad, Finset.sup'_le_iff]; intro i _; simpa [greedyAt] using hC0,
        fun _ ↦ by simp [lptCnt]⟩
    | succ t ih =>
      have ht_le : t ≤ k₀ := Nat.succ_le_succ_iff.mp ht
      obtain ⟨ih_max, ih_le2⟩ := ih (by omega)
      set st := greedyAt m w t; set i0 := argMinLoad m st.1
      let M1 := Finset.univ.filter fun k : Fin m ↦ lptCnt m w t k = 1
      have hpair_bad : ∀ c : ℝ, (∀ k ∈ M1, c ≤ st.1 k) → Cstar < c + w t →
          (∀ k : Fin m, 0 < lptCnt m w t k) → False := by
        intro c hc hgt_c hall_pos
        have hsum_2m : 2 * m ≤ t + M1.card := by
          have hfib : t = ∑ k : Fin m, lptCnt m w t k := by
            simpa [lptCnt] using Finset.card_eq_sum_card_fiberwise (f := st.2)
              (s := Finset.range t) (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _)
          have hle2 : ∑ _k : Fin m, 2 ≤
              ∑ k : Fin m, (lptCnt m w t k + if k ∈ M1 then 1 else 0) := Finset.sum_le_sum fun k _ ↦
            by have hpk := hall_pos k; by_cases hm : k ∈ M1
               · simp [hm, (Finset.mem_filter.mp hm).2]
               · have hne : lptCnt m w t k ≠ 1 := fun h1 ↦
                   hm (Finset.mem_filter.mpr ⟨Finset.mem_univ k, h1⟩)
                 simp only [hm, ↓reduceIte]; omega
          simp only [Finset.sum_const, Finset.card_fin, smul_eq_mul, Finset.sum_add_distrib,
            Finset.sum_ite_mem, Finset.univ_inter] at hle2; omega
        have hex : ∀ k ∈ M1, ∃ u ∈ Finset.range t, st.2 u = k ∧ c ≤ w u := fun k hk ↦ by
          obtain ⟨u, hu⟩ := Finset.card_eq_one.mp (Finset.mem_filter.mp hk).2
          have hm : u ∈ (Finset.range t).filter (fun v ↦ st.2 v = k) :=
            hu ▸ Finset.mem_singleton_self u
          refine ⟨u, (Finset.mem_filter.mp hm).1, (Finset.mem_filter.mp hm).2, ?_⟩
          have hl := hc k hk; rw [greedyAt_loads_eq, hu, Finset.sum_singleton] at hl; exact hl
        choose uOf huOf using fun k : M1 ↦ hex k.1 k.2
        let B1 : Finset ℕ := M1.attach.image fun k ↦ uOf k
        have hB1_sub : B1 ⊆ Finset.range (t + 1) := fun u hu ↦ by
          obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hu
          exact Finset.mem_range.mpr (Nat.lt_succ_of_lt (Finset.mem_range.mp (huOf k).1))
        have hB1_card : B1.card = M1.card := by
          rw [Finset.card_image_of_injOn (fun k₁ _ k₂ _ heq ↦ Subtype.ext
            ((huOf k₁).2.1.symm.trans ((congrArg st.2 heq).trans (huOf k₂).2.1))),
            Finset.card_attach]
        have halone : ∀ u ∈ B1, ∀ v ∈ Finset.range (t + 1), φopt u = φopt v → u = v := by
          intro u hu v hv heqφ; by_contra huv; obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hu
          have hv_le : v ≤ t := Nat.lt_succ_iff.mp (Finset.mem_range.mp hv)
          have hsub : ({uOf k, v} : Finset ℕ) ⊆
              (Finset.range (k₀ + 1)).filter (fun z ↦ φopt z = φopt (uOf k)) :=
            Finset.insert_subset_iff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_range.mpr
              (Nat.lt_succ_of_le ((Finset.mem_range.mp (huOf k).1).le.trans ht_le)), rfl⟩,
              Finset.singleton_subset_iff.mpr (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr
                (Nat.lt_succ_of_le (hv_le.trans ht_le)), heqφ.symm⟩)⟩
          have hsum_uv : w (uOf k) + w v ≤ Cstar := by
            have hle_sum := Finset.sum_le_sum_of_subset_of_nonneg hsub fun z hz _ ↦
              (lt_of_le_of_lt (div_nonneg hC0 (by norm_num))
                (hpt z (Nat.lt_succ_iff.mp (Finset.mem_range.mp
                  (Finset.mem_filter.mp hz).1)))).le
            rw [Finset.sum_pair huv] at hle_sum
            exact hle_sum.trans (hopt _)
          linarith [(huOf k).2.2, hmono v t ht_le hv_le]
        have hpig := pigeonhole_alone_le hB1_sub φopt halone (hopt_card t ht_le)
        rw [Finset.card_range, hB1_card] at hpig; omega
      have hi0_le1 : lptCnt m w t i0 ≤ 1 := by
        by_contra h2; have hge2 : 2 ≤ lptCnt m w t i0 := by omega
        have hload_ge : ∀ k : Fin m, 2 * w t ≤ st.1 k := fun k ↦ by
          refine le_trans ?_ (argMinLoad_le m st.1 k); rw [greedyAt_loads_eq]
          have hcR : (2 : ℝ) ≤ (lptCnt m w t i0 : ℝ) := by exact_mod_cast hge2
          calc 2 * w t ≤ (lptCnt m w t i0 : ℝ) * w t := by nlinarith [hpt t ht_le]
            _ = ∑ _u ∈ (Finset.range t).filter (fun u ↦ st.2 u = i0), w t := by
                rw [lptCnt, Finset.sum_const, nsmul_eq_mul]
            _ ≤ ∑ u ∈ (Finset.range t).filter (fun u ↦ st.2 u = i0), w u :=
                Finset.sum_le_sum fun u hu ↦
                  hmono u t ht_le (Finset.mem_range.mp (Finset.mem_filter.mp hu).1).le
        exact hpair_bad (2 * w t) (fun k _ ↦ hload_ge k) (by linarith [hpt t ht_le]) fun k ↦ by
          by_contra hk0
          have hz : st.1 k = 0 := by
            rw [greedyAt_loads_eq, Finset.card_eq_zero.mp (Nat.eq_zero_of_not_pos hk0),
              Finset.sum_empty]
          linarith [hload_ge k, hpt t ht_le]
      have hnew_le : st.1 i0 + w t ≤ Cstar := by
        by_cases hM0 : ∃ iz : Fin m, lptCnt m w t iz = 0
        · obtain ⟨iz, hiz⟩ := hM0
          have hiz' : (Finset.range t).filter (fun u ↦ st.2 u = iz) = ∅ :=
            Finset.card_eq_zero.mp (by dsimp [lptCnt, st] at hiz; exact hiz)
          have hiz0 : st.1 iz = 0 := by rw [greedyAt_loads_eq, hiz', Finset.sum_empty]
          linarith [argMinLoad_le m st.1 iz, hbound t ht_le]
        · by_contra hgt_s; push Not at hgt_s
          exact hpair_bad (st.1 i0) (fun k _ ↦ argMinLoad_le m st.1 k) hgt_s
            fun k ↦ Nat.pos_of_ne_zero fun hk0 ↦ hM0 ⟨k, hk0⟩
      refine ⟨?_, fun i ↦ ?_⟩
      · rw [maxLoad, Finset.sup'_le_iff]; intro i _
        change (if i = i0 then st.1 i0 + w t else st.1 i) ≤ Cstar
        split_ifs with hi
        · exact hi ▸ hnew_le
        · exact (Finset.le_sup' st.1 (Finset.mem_univ i)).trans ih_max
      · rw [lptCnt_succ]; have hi2 := ih_le2 i
        change lptCnt m w t i + (if i = i0 then 1 else 0) ≤ 2
        by_cases hi : i = i0
        · subst hi; simp_all
        · simp_all
  exact (hmain (k₀ + 1) le_rfl).1

/-- **Graham (1969) `(4/3 - 1/(3m))` LPT Approximation Bound (`article.tex:558`)**: under standard
Lean axioms, `ipmsMakespan s (lptAssign m s) ≤ (4 / 3 - 1 / (3 * m)) * ipmsOptMakespan m s`. -/
theorem lptMakespan_le_graham (m : ℕ) [NeZero m] {J : Type*} [Fintype J] [DecidableEq J]
    (s : J → ℕ) :
    ipmsMakespan s (lptAssign m s) ≤ (4 / 3 - 1 / (3 * (m : ℝ))) * ipmsOptMakespan m s := by
  classical
  let L := lptOrder s; let w : ℕ → ℝ := fun t ↦ if h : t < L.length then (s (L[t]'h) : ℝ) else 0
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_neZero m)
  have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast Nat.pos_of_neZero m
  have hw_nn : ∀ t, 0 ≤ w t := fun t ↦ by
    dsimp [w]; split_ifs <;> [exact Nat.cast_nonneg _; exact le_rfl]
  have hnod : L.Nodup := (lptOrder_perm s).nodup_iff.mpr (Finset.nodup_toList _)
  have hsort : L.Pairwise (fun a b ↦ s b ≤ s a) := lptOrder_pairwise s
  let C_LPT := maxLoad m (greedyAt m w L.length).1; let Cstar := ipmsOptMakespan m s
  have hCstar_nn : 0 ≤ Cstar :=
    Scheduling.optimalUniformMakespan_nonneg (fun _ ↦ by norm_num) (fun _ ↦ Nat.cast_nonneg _)
  rw [ipmsMakespan_lptAssign_eq]; change C_LPT ≤ (4 / 3 - 1 / (3 * (m : ℝ))) * Cstar
  rcases eq_or_lt_of_le (show 0 ≤ C_LPT from (greedyAt_loads_eq m w L.length 0 ▸
    Finset.sum_nonneg fun t _ ↦ hw_nn t).trans
      (Finset.le_sup' _ (Finset.mem_univ (0 : Fin m)))) with h0 | hpos
  · have hdiv : 1 / (3 * (m : ℝ)) ≤ 1 / 3 := one_div_le_one_div_of_le (by norm_num) (by linarith)
    exact h0 ▸ mul_nonneg (by linarith) hCstar_nn
  · have hex : ∃ k, k ≤ L.length ∧ maxLoad m (greedyAt m w k).1 = C_LPT := ⟨L.length, le_rfl, rfl⟩
    let k := Nat.find hex; have hk_le := (Nat.find_spec hex).1; have hk_eq := (Nat.find_spec hex).2
    have hk_pos : 0 < k := by
      by_contra h0; have hk0 : k = 0 := by omega
      have hz : maxLoad m (greedyAt m w 0).1 = 0 := by rw [maxLoad]; simp [greedyAt]
      have hkeq0 : maxLoad m (greedyAt m w k).1 = C_LPT := hk_eq
      rw [hk0, hz] at hkeq0; linarith
    let k₀ := k - 1; have hk_succ : k = k₀ + 1 := by omega
    have hk₀ : k₀ < L.length := by omega
    have hk₀_lt_max : maxLoad m (greedyAt m w k₀).1 < C_LPT := by
      refine lt_of_le_of_ne ?_ (fun hbad ↦
        Nat.find_min hex (show k₀ < k by omega) ⟨by omega, hbad⟩)
      calc maxLoad m (greedyAt m w k₀).1
          ≤ maxLoad m (greedyAt m w (k₀ + 1)).1 := by
            rw [maxLoad, maxLoad, Finset.sup'_le_iff]; intro i _
            refine le_trans ?_ (Finset.le_sup' _ (Finset.mem_univ i))
            dsimp [greedyAt]; split_ifs with hi <;> [rw [hi]; skip] <;> linarith [hw_nn k₀]
        _ = C_LPT := by rw [← hk_succ]; exact hk_eq
    set st₀ := greedyAt m w k₀; set i_star := argMinLoad m st₀.1
    have hst_last : st₀.1 i_star + w k₀ = C_LPT := by
      have hmax : maxLoad m (greedyAt m w (k₀ + 1)).1 = C_LPT := hk_succ ▸ hk_eq
      rw [maxLoad] at hmax
      obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (greedyAt m w (k₀ + 1)).1
      rw [← hmax, hi]; have hii : i = i_star := by
        by_contra hne; have h1 : (greedyAt m w (k₀ + 1)).1 i = st₀.1 i := by
          dsimp [greedyAt]; simp [st₀, i_star, hne]
        have := Finset.le_sup' st₀.1 (Finset.mem_univ i); rw [← maxLoad] at this; linarith
      subst hii; dsimp [greedyAt]; simp [st₀, i_star]
    obtain ⟨φopt_J, hφopt⟩ := Scheduling.exists_uniformMakespan_eq_optimalUniformMakespan
      (fun _ : Fin m ↦ (1 : ℝ)) (fun j ↦ (s j : ℝ))
    let φopt : ℕ → Fin m := fun t ↦ if h : t < L.length then φopt_J (L[t]'h) else 0
    have hopt_k₀ : ∀ i : Fin m,
        ∑ t ∈ (Finset.range (k₀ + 1)).filter (fun t ↦ φopt t = i), w t ≤ Cstar := fun i ↦ by
      let S_i := (Finset.range (k₀ + 1)).filter fun t ↦ φopt t = i
      let idxJ : ℕ → J := fun t ↦ if h : t < L.length then L[t]'h else L[k₀]'hk₀
      have hsub : S_i.image idxJ ⊆ Finset.univ.filter (fun j : J ↦ φopt_J j = i) := fun j hj ↦ by
        obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hj
        have htL : t < L.length := by have := Finset.mem_range.mp (Finset.mem_filter.mp ht).1; omega
        have hfi := (Finset.mem_filter.mp ht).2; simp only [φopt, htL, ↓reduceDIte] at hfi
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [idxJ, htL, hfi]⟩
      have hinj : Set.InjOn idxJ S_i := fun a ha b hb heq ↦ by
        have haL : a < L.length := by have := Finset.mem_range.mp (Finset.mem_filter.mp ha).1; omega
        have hbL : b < L.length := by have := Finset.mem_range.mp (Finset.mem_filter.mp hb).1; omega
        simp only [idxJ, haL, hbL, ↓reduceDIte] at heq
        exact (List.Nodup.idxOf_getElem hnod a haL).symm.trans
          ((congrArg L.idxOf heq).trans (List.Nodup.idxOf_getElem hnod b hbL))
      have hsum_eq : ∑ t ∈ S_i, w t ≤
          ∑ j ∈ Finset.univ.filter (fun j : J ↦ φopt_J j = i), (s j : ℝ) :=
        le_of_eq_of_le ((Finset.sum_congr rfl fun t ht ↦ by
          have htL : t < L.length := by
            have := Finset.mem_range.mp (Finset.mem_filter.mp ht).1; omega
          simp [w, idxJ, htL]).trans (Finset.sum_image (f := fun j : J ↦ (s j : ℝ)) hinj).symm)
          (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ Nat.cast_nonneg _)
      have hload_le := Scheduling.uniformMachineLoad_le_uniformMakespan (fun _ : Fin m ↦ (1 : ℝ))
        (fun j ↦ (s j : ℝ)) φopt_J i
      rw [Scheduling.uniformMachineLoad_eq_filter, div_one, hφopt] at hload_le
      exact hsum_eq.trans hload_le
    by_cases hpa : w k₀ ≤ Cstar / 3
    · have hsum_st : (m : ℝ) * (C_LPT - w k₀) ≤ ∑ i : Fin m, st₀.1 i := by
        calc (m : ℝ) * (C_LPT - w k₀) = ∑ _i : Fin m, (C_LPT - w k₀) := by
              rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
          _ ≤ ∑ i : Fin m, st₀.1 i := Finset.sum_le_sum fun i _ ↦ by
              have := argMinLoad_le m st₀.1 i; linarith
      have hsum_tot : ∑ i : Fin m, st₀.1 i + w k₀ ≤ (m : ℝ) * Cstar := by
        rw [greedyAt_sum_loads, ← Finset.sum_range_succ,
          ← Finset.sum_fiberwise_of_maps_to (s := Finset.range (k₀ + 1)) (t := Finset.univ)
            (g := φopt) (fun _ _ ↦ Finset.mem_univ _) w]
        exact (Finset.sum_le_sum fun i _ ↦ hopt_k₀ i).trans_eq
          (by rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul])
      have hmul : (m : ℝ) * C_LPT ≤ (m : ℝ) * Cstar + ((m : ℝ) - 1) * (Cstar / 3) := by nlinarith
      rw [show (4 / 3 - 1 / (3 * (m : ℝ))) * Cstar =
          (Cstar * (m : ℝ) + ((m : ℝ) - 1) * (Cstar / 3)) / (m : ℝ) by field_simp; ring]
      exact (le_div_iff₀ hm_pos).mpr (by linarith)
    · have hmono : ∀ a b, b ≤ k₀ → a ≤ b → w b ≤ w a := fun a b hb hab ↦ by
        rcases eq_or_lt_of_le hab with rfl | hlt
        · exact le_rfl
        · have hbL := lt_of_le_of_lt hb hk₀; have haL := lt_trans hlt hbL
          simp only [w, hbL, haL, ↓reduceDIte]
          exact Nat.cast_le.mpr (List.pairwise_iff_getElem.mp hsort a b haL hbL hlt)
      have hcase2 := graham_small_case w k₀ hmono Cstar hCstar_nn (lt_of_not_ge hpa) φopt hopt_k₀
      have hdiv : 1 / (3 * (m : ℝ)) ≤ 1 / 3 := one_div_le_one_div_of_le (by norm_num) (by linarith)
      rw [show C_LPT = maxLoad m (greedyAt m w (k₀ + 1)).1 from hk_succ ▸ hk_eq.symm]
      exact hcase2.trans (le_mul_of_one_le_left hCstar_nn (by linarith))

/-- Corollary (`article.tex:558`): Graham's `4/3` approximation guarantee for LPT. -/
theorem lptMakespan_le_four_thirds (m : ℕ) [NeZero m] {J : Type*} [Fintype J] [DecidableEq J]
    (s : J → ℕ) : ipmsMakespan s (lptAssign m s) ≤ (4 / 3 : ℝ) * ipmsOptMakespan m s := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_neZero m)
  have hopt_nn : 0 ≤ ipmsOptMakespan m s :=
    Scheduling.optimalUniformMakespan_nonneg (fun _ ↦ by norm_num) (fun _ ↦ Nat.cast_nonneg _)
  refine (lptMakespan_le_graham m s).trans (mul_le_mul_of_nonneg_right ?_ hopt_nn)
  have : 0 < 1 / (3 * (m : ℝ)) := by positivity
  linarith

/-- Two-stage exponential + binary search from Algorithm 3 (`alg::binarysearch`,
`article.tex:965-1005`), repairing the `2^P` vs `2^p` typo at line 980. -/
def ipmsBinarySearch (P : ℕ → Bool) (LB UB p : ℕ) (isFirstStage : Bool) : ℕ :=
  if h : LB < UB then
    let W := if isFirstStage then min (LB + 2 ^ p - 1) (UB - 1) else (LB + UB) / 2
    if P W then ipmsBinarySearch P LB W (if isFirstStage then p + 1 else p) false
    else ipmsBinarySearch P (W + 1) UB (if isFirstStage then p + 1 else p) isFirstStage
  else LB
termination_by UB - LB
decreasing_by all_goals split_ifs <;> have hpow : 1 ≤ 2 ^ p := Nat.one_le_two_pow <;> omega

/-- Number of feasibility calls made by `ipmsBinarySearch`. -/
def ipmsBinarySearchSteps (P : ℕ → Bool) (LB UB p : ℕ) (isFirstStage : Bool) : ℕ :=
  if h : LB < UB then
    let W := if isFirstStage then min (LB + 2 ^ p - 1) (UB - 1) else (LB + UB) / 2
    1 + if P W then ipmsBinarySearchSteps P LB W (if isFirstStage then p + 1 else p) false
        else ipmsBinarySearchSteps P (W + 1) UB (if isFirstStage then p + 1 else p) isFirstStage
  else 0
termination_by UB - LB
decreasing_by all_goals split_ifs <;> have hpow : 1 ≤ 2 ^ p := Nat.one_le_two_pow <;> omega

/-- Step count bound: `ipmsBinarySearchSteps P LB UB p isFirstStage ≤ UB - LB`. -/
theorem ipmsBinarySearchSteps_le (P : ℕ → Bool) (LB UB p : ℕ) (isFirstStage : Bool) :
    ipmsBinarySearchSteps P LB UB p isFirstStage ≤ UB - LB := by
  induction n : UB - LB using Nat.strong_induction_on generalizing LB UB p isFirstStage with
  | ind n ih =>
    rw [ipmsBinarySearchSteps]; by_cases hlt : LB < UB
    · simp only [hlt, ↓reduceDIte]
      set W := if isFirstStage then min (LB + 2 ^ p - 1) (UB - 1) else (LB + UB) / 2
      have hpow : 1 ≤ 2 ^ p := Nat.one_le_two_pow
      have hWL : LB ≤ W := by dsimp [W]; split_ifs <;> omega
      have hWU : W < UB := by dsimp [W]; split_ifs <;> omega
      by_cases hP : P W = true
      · simp only [hP, ↓reduceIte]
        have := ih (W - LB) (by omega) LB W (if isFirstStage then p + 1 else p) false rfl; omega
      · simp only [hP, Bool.false_eq_true, ↓reduceIte]
        have := ih (UB - (W + 1)) (by omega) (W + 1) UB
          (if isFirstStage then p + 1 else p) isFirstStage rfl; omega
    · simp only [hlt, ↓reduceDIte]; exact Nat.zero_le _

/-- **Algorithm 3 Optimality (`alg::binarysearch`, `article.tex:965-1005`)**: for any
upward-monotone oracle `P` on `[LB, UB]` with `P UB = true`, `ipmsBinarySearch` finds the exact
minimum. -/
theorem ipmsBinarySearch_eq_min (P : ℕ → Bool) {LB UB : ℕ} (hle : LB ≤ UB) (hUB : P UB = true)
    (hmono : ∀ a b, LB ≤ a → a ≤ b → b ≤ UB → P a = true → P b = true)
    (p : ℕ) (isFirstStage : Bool) :
    LB ≤ ipmsBinarySearch P LB UB p isFirstStage ∧
      ipmsBinarySearch P LB UB p isFirstStage ≤ UB ∧
      P (ipmsBinarySearch P LB UB p isFirstStage) = true ∧
      ∀ c, LB ≤ c → c < ipmsBinarySearch P LB UB p isFirstStage → P c = false := by
  induction n : UB - LB using Nat.strong_induction_on generalizing LB UB p isFirstStage with
  | ind n ih =>
    rw [ipmsBinarySearch]; by_cases hlt : LB < UB
    · simp only [hlt, ↓reduceDIte]
      set W := if isFirstStage then min (LB + 2 ^ p - 1) (UB - 1) else (LB + UB) / 2
      have hpow : 1 ≤ 2 ^ p := Nat.one_le_two_pow
      have hWL : LB ≤ W := by dsimp [W]; split_ifs <;> omega
      have hWU : W < UB := by dsimp [W]; split_ifs <;> omega
      by_cases hP : P W = true
      · simp only [hP, ↓reduceIte]
        have hres := ih (W - LB) (by omega) hWL hP
          (fun a b ha hab hb ↦ hmono a b ha hab (hb.trans hWU.le))
          (if isFirstStage then p + 1 else p) false rfl
        exact ⟨hres.1, hres.2.1.trans hWU.le, hres.2.2.1, hres.2.2.2⟩
      · simp only [hP, Bool.false_eq_true, ↓reduceIte]
        have hres := ih (UB - (W + 1)) (by omega) hWU hUB
          (fun a b ha hab hb ↦ hmono a b (by omega) hab hb)
          (if isFirstStage then p + 1 else p) isFirstStage rfl
        refine ⟨hWL.trans ((Nat.le_succ W).trans hres.1), hres.2.1, hres.2.2.1, fun c hc1 hc2 ↦ ?_⟩
        by_cases hcW : c ≤ W
        · by_contra hct
          exact absurd (hmono c W hc1 hcW hWU.le (Bool.eq_true_of_not_eq_false hct)) hP
        · exact hres.2.2.2 c (by omega) hc2
    · simp only [hlt, ↓reduceDIte]
      exact ⟨le_rfl, hle, (le_antisymm hle (not_lt.mp hlt)) ▸ hUB, fun c _ _ ↦ by omega⟩

/-- On stage 2 (`isFirstStage = false`), `ipmsBinarySearch` coincides with
`Scheduling.binarySearchMin` for any upward-monotone oracle `P` on `[LB, UB]` with `P UB = true`.
-/
theorem ipmsBinarySearch_false_eq_binarySearchMin (P : ℕ → Bool) {LB UB : ℕ} (hle : LB ≤ UB)
    (hUB : P UB = true) (hmono : ∀ a b, LB ≤ a → a ≤ b → b ≤ UB → P a = true → P b = true)
    (p : ℕ) : ipmsBinarySearch P LB UB p false = Scheduling.binarySearchMin P LB UB := by
  have ha := ipmsBinarySearch_eq_min P hle hUB hmono p false
  have hb := Scheduling.binarySearchMin_isMin P hle hUB hmono
  refine le_antisymm ?_ ?_ <;> by_contra hlt <;> [have hf := ha.2.2.2 _ hb.1 (not_le.mp hlt);
    have hf := hb.2.2.2 _ ha.1 (not_le.mp hlt)]
  · exact absurd hb.2.2.1 (by simp [hf])
  · exact absurd ha.2.2.1 (by simp [hf])

/-- Concrete IPMS feasibility oracle `ipmsOptMakespan m s ≤ W` (equivalent by
`ipms_le_iff_exists_csp` to `∃ CSP solution with ≤ m patterns`). -/
noncomputable def ipmsFeasOracle (m : ℕ) [NeZero m] {J : Type*} [Fintype J]
    (s : J → ℕ) (W : ℕ) : Bool :=
  let _ := Classical.propDecidable; decide (ipmsOptMakespan m s ≤ (W : ℝ))

/-- **Algorithm 3 Full IPMS Optimality (`article.tex:558, 965-1005`)**: starting from
`LB = ipmsLB m s` and `UB = ipmsNatMakespan s (lptAssign m s)`, `ipmsBinarySearch` returns the
exact optimal makespan `ipmsOptMakespan m s`. -/
theorem ipmsBinarySearch_exact_optimal (m : ℕ) [NeZero m] {J : Type*} [Fintype J]
    [DecidableEq J] (s : J → ℕ) :
    (ipmsBinarySearch (ipmsFeasOracle m s) (ipmsLB m s)
      (ipmsNatMakespan s (lptAssign m s)) 0 true : ℝ) = ipmsOptMakespan m s := by
  classical
  obtain ⟨C, hC⟩ := exists_nat_eq_ipmsOptMakespan m s
  have hLB_C : ipmsLB m s ≤ C := Nat.cast_le.mp (hC.symm ▸ ipmsLB_le_optMakespan m s)
  have hC_UB : C ≤ ipmsNatMakespan s (lptAssign m s) := by
    rw [← Nat.cast_le (α := ℝ), hC, ipmsNatMakespan_cast, ipmsOptMakespan]
    exact Scheduling.optimalUniformMakespan_le _ _ _
  have hmono : ∀ a b, ipmsLB m s ≤ a → a ≤ b → b ≤ ipmsNatMakespan s (lptAssign m s) →
      ipmsFeasOracle m s a = true → ipmsFeasOracle m s b = true := fun a b _ hab _ ha ↦ by
    simp only [ipmsFeasOracle, decide_eq_true_eq] at ha ⊢; exact ha.trans (Nat.cast_le.mpr hab)
  have hUB_t : ipmsFeasOracle m s (ipmsNatMakespan s (lptAssign m s)) = true := by
    simp only [ipmsFeasOracle, decide_eq_true_eq, ← hC, Nat.cast_le]; exact hC_UB
  have hres := ipmsBinarySearch_eq_min (ipmsFeasOracle m s) (hLB_C.trans hC_UB) hUB_t hmono 0 true
  set ans := ipmsBinarySearch (ipmsFeasOracle m s) (ipmsLB m s)
    (ipmsNatMakespan s (lptAssign m s)) 0 true
  have hC_le : C ≤ ans := by
    have hpt := hres.2.2.1; simp only [ipmsFeasOracle, decide_eq_true_eq, ← hC, Nat.cast_le] at hpt
    exact hpt
  have hans_le : ans ≤ C := by
    by_contra hgt; have hf := hres.2.2.2 C hLB_C (not_le.mp hgt)
    simp only [ipmsFeasOracle, decide_eq_false_iff_not, ← hC, Nat.cast_le] at hf; exact hf le_rfl
  rw [← hC, Nat.cast_inj]; exact le_antisymm hans_le hC_le

end IPMS
end Papers.arxiv_2308_03595
