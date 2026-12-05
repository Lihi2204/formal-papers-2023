module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuxuan Yang, "Weak degeneracy of regular
   graphs", arXiv:2309.12670v1, https://arxiv.org/abs/2309.12670v1. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.DPColoring
public import PaperLib.Combinatorics.SimpleGraph.WeakDegeneracy

/-!
# Lower Bounds on Weak Degeneracy of Regular Graphs

Formalizes the coloring hierarchy and lower-bound results of Yuxuan Yang, *Weak degeneracy of
regular graphs* (`arXiv:2309.12670v1`, Sections 1–2), under standard Lean axioms:

1. Online DP-paintability of weakly `f`-degenerate graphs (`IsWeaklyFDegenerate.isDPPaintable_succ`,
   `IsWeaklyDegenerate.isDPPaintable_succ`, `dpPaintNumber_le_weakDegeneracy_add_one`) and the
   six-parameter coloring inequality chain (`coloring_bounds_of_weakDegeneracy`).
2. Bernshteyn and Lee's double-counting lower bound $\mathrm{wd}(G) \ge d - \sqrt{2n}$ for every
   $d$-regular graph on $n \ge 2$ vertices (`bernshteyn_lee_regular_lower_bound`).
3. Removal-sequence suffix sums (`weakSuffixSum`), the exact step-drop identity
   (`weakSuffixSum_sub_succ_eq`), step and terminal lower bounds (`weakSuffixSum_sub_succ_ge`,
   `weakSuffixSum_last_ge`), and the tight lower bound $\mathrm{wd}(G) \ge \lfloor d/2 \rfloor + 1$
   for every nonempty finite $d$-regular graph with $d \ge 1$
   (`weakDegeneracy_ge_of_isRegularOfDegree`).
4. Complete characterization of the $d = 0$ boundary case
   (`weakDegeneracy_eq_zero_of_isRegularOfDegree_zero`, `not_weakDegeneracy_ge_at_zero_fin_two`,
   `not_exists_regular_zero_weakDegeneracy_eq_one`); see `README.md` (`## Formalization Notes`).

## Main declarations

- `Papers.arxiv_2309_12670.IsWeaklyFDegenerate.isDPPaintable_succ`,
  `Papers.arxiv_2309_12670.IsWeaklyDegenerate.isDPPaintable_succ`,
  `Papers.arxiv_2309_12670.dpPaintNumber_le_weakDegeneracy_add_one`,
  `Papers.arxiv_2309_12670.coloring_bounds_of_weakDegeneracy`
- `Papers.arxiv_2309_12670.bernshteyn_lee_regular_lower_bound`
- `Papers.arxiv_2309_12670.weakSuffixSum`,
  `Papers.arxiv_2309_12670.saveIndicator_le_weakStepVal_diag`,
  `Papers.arxiv_2309_12670.weakSuffixSum_sub_succ_eq`,
  `Papers.arxiv_2309_12670.weakSuffixSum_sub_succ_ge`,
  `Papers.arxiv_2309_12670.weakSuffixSum_last_ge`,
  `Papers.arxiv_2309_12670.weakDegeneracy_ge_of_isRegularOfDegree`
- `Papers.arxiv_2309_12670.weakDegeneracy_eq_zero_of_isRegularOfDegree_zero`,
  `Papers.arxiv_2309_12670.not_weakDegeneracy_ge_at_zero_fin_two`,
  `Papers.arxiv_2309_12670.not_exists_regular_zero_weakDegeneracy_eq_one`

## Source correspondence

Anchored to `arXiv:2309.12670v1`:

- Proposition 1 (Section 1): `IsWeaklyFDegenerate.isDPPaintable_succ`,
  `IsWeaklyDegenerate.isDPPaintable_succ`, `dpPaintNumber_le_weakDegeneracy_add_one`,
  `coloring_bounds_of_weakDegeneracy`.
- Proposition 2 (Section 1): `bernshteyn_lee_regular_lower_bound`.
- Theorem 2, Eq. (2.1), Eq. (2.2), and Eq. (2.3) (Sections 1–2): `weakSuffixSum`,
  `weakSuffixSum_def`, `weakSuffixSum_zero`, `weakSuffixSum_zero_const`, `weakSuffixSum_last`,
  `saveIndicator_le_weakStepVal_diag`, `weakSuffixSum_sub_succ_eq`, `weakSuffixSum_sub_succ_ge`,
  `weakSuffixSum_last_ge`, `weakDegeneracy_ge_of_isRegularOfDegree`.
- Boundary analysis at $d = 0$: `weakDegeneracy_eq_zero_of_isRegularOfDegree_zero`,
  `not_weakDegeneracy_ge_at_zero_fin_two`, `not_exists_regular_zero_weakDegeneracy_eq_one`.
-/

@[expose] public section

open scoped Finset
open SimpleGraph

namespace Papers.arxiv_2309_12670

/-! ### 1. Weak Degeneracy, DP-Paintability, and Coloring Hierarchy -/

section ColoringHierarchy

/-- Every weakly `f`-degenerate simple graph is `(fun v ↦ f v + 1)`-DP-paintable. -/
theorem IsWeaklyFDegenerate.isDPPaintable_succ {V : Type*} {G : SimpleGraph V} {f : V → ℕ}
    (h : G.IsWeaklyFDegenerate f) : G.IsDPPaintable (fun v ↦ f v + 1) := by
  induction h with
  | empty G' f' => exact .empty G' (fun v ↦ f' v + 1)
  | @delete V' G' f' u hleg _ ih =>
    refine IsDPPaintable.of_delete_step u (Nat.le_add_left 1 (f' u)) (fun v ↦ ⟨fun hadj ↦ ?_,
      fun hnot ↦ ?_⟩) ih
    · have hfv : 1 ≤ f' v.1 := isLegalDelete_iff.mp hleg hadj
      rw [deleteNext_of_adj hadj]
      omega
    · rw [deleteNext_of_not_adj hnot]
  | @deleteSave V' G' f' u w hleg _ ih =>
    obtain ⟨hadj_uw, hlt_uw, hrest_leg⟩ := isLegalDeleteSave_iff.mp hleg
    refine IsDPPaintable.of_deleteSave_step hadj_uw (Nat.add_lt_add_right hlt_uw 1) ?_
      (fun v ↦ ⟨fun hne hadj ↦ ?_, fun hnot ↦ ?_⟩) ih
    · rw [deleteSaveNext_saved (v := ⟨w, hadj_uw.ne.symm⟩) rfl]
    · have hfv : 1 ≤ f' v.1 := hrest_leg hadj hne
      rw [deleteSaveNext_of_adj_ne hadj hne]
      omega
    · rw [deleteSaveNext_of_not_adj w hnot]

/-- Every weakly `d`-degenerate simple graph is uniformly `(d + 1)`-DP-paintable. -/
theorem IsWeaklyDegenerate.isDPPaintable_succ {V : Type*} {G : SimpleGraph V} {d : ℕ}
    (h : G.IsWeaklyDegenerate d) : G.IsDPPaintable (fun _ ↦ d + 1) :=
  IsWeaklyFDegenerate.isDPPaintable_succ (isWeaklyDegenerate_iff.mp h)

/-- On any finite simple graph `G`, the DP-paint number satisfies
`G.dpPaintNumber ≤ G.weakDegeneracy + 1`. -/
theorem dpPaintNumber_le_weakDegeneracy_add_one {V : Type*} [Finite V] (G : SimpleGraph V) :
    G.dpPaintNumber ≤ G.weakDegeneracy + 1 :=
  (G.dpPaintNumber_le_iff _).mpr
    (IsWeaklyDegenerate.isDPPaintable_succ G.isWeaklyDegenerate_weakDegeneracy_of_finite)

/-- On any finite simple graph `G`, the chromatic number, list chromatic number, DP-chromatic
number, DP-paint number, weak degeneracy, and classical degeneracy satisfy
$\chi(G) \le \chi_{\ell}(G) \le \chi_{\mathrm{DP}}(G) \le \chi_{\mathrm{DPP}}(G) \le
\mathrm{wd}(G) + 1 \le \mathrm{d}(G) + 1$. -/
theorem coloring_bounds_of_weakDegeneracy {V : Type*} [Finite V] (G : SimpleGraph V) :
    G.chromaticNumber ≤ G.listChromaticNumber ∧
      G.chromaticNumber.toNat ≤ G.listChromaticNumber ∧
      G.listChromaticNumber ≤ G.dpChromaticNumber ∧
      G.dpChromaticNumber ≤ G.dpPaintNumber ∧
      G.dpPaintNumber ≤ G.weakDegeneracy + 1 ∧
      G.weakDegeneracy + 1 ≤ G.degeneracy + 1 :=
  ⟨G.isChoosable_listChromaticNumber.colorable.chromaticNumber_le,
    G.toNat_chromaticNumber_le_listChromaticNumber,
    G.listChromaticNumber_le_dpChromaticNumber,
    G.dpChromaticNumber_le_dpPaintNumber,
    dpPaintNumber_le_weakDegeneracy_add_one G,
    Nat.add_le_add_right G.weakDegeneracy_le_degeneracy 1⟩

end ColoringHierarchy

/-! ### 2. Neighborhood Partition and Bernshteyn–Lee Regular Lower Bound -/

section BernshteynLeeBound

private def laterNeighborFinset {V : Type*} {n : ℕ} (G : SimpleGraph V) [DecidableRel G.Adj]
    (ord : Fin n ≃ V) (i : Fin n) : Finset (Fin n) :=
  Finset.univ.filter fun j : Fin n ↦ i < j ∧ G.Adj (ord i) (ord j)

private lemma card_earlierNeighborFinset_add_later_eq_degree {V : Type*} [Fintype V] {n : ℕ}
    (G : SimpleGraph V) [DecidableRel G.Adj] (ord : Fin n ≃ V) (i : Fin n) :
    #(G.earlierNeighborFinset ord i) + #(laterNeighborFinset G ord i) = G.degree (ord i) := by
  have hdisj : Disjoint (G.earlierNeighborFinset ord i) (laterNeighborFinset G ord i) :=
    Finset.disjoint_left.mpr fun j hj₁ hj₂ ↦
      lt_asymm (mem_earlierNeighborFinset.mp hj₁).1 (Finset.mem_filter.mp hj₂).2.1
  rw [← Finset.card_union_of_disjoint hdisj, ← G.card_neighborFinset_eq_degree (ord i)]
  refine Finset.card_bij (fun j _ ↦ ord j) (fun j hj ↦ ?_)
    (fun _ _ _ _ h ↦ ord.injective h) (fun v hv ↦ ?_)
  · rcases Finset.mem_union.mp hj with hj₁ | hj₂
    · exact (mem_neighborFinset G (ord i) (ord j)).mpr (mem_earlierNeighborFinset.mp hj₁).2.symm
    · exact (mem_neighborFinset G (ord i) (ord j)).mpr (Finset.mem_filter.mp hj₂).2.2
  · have hadj : G.Adj (ord i) v := (mem_neighborFinset G (ord i) v).mp hv
    let j : Fin n := ord.symm v
    have hj_adj : G.Adj (ord i) (ord j) := by simpa [j] using hadj
    have hne : j ≠ i := fun hji ↦ G.loopless.irrefl (ord i) (hji ▸ hj_adj)
    refine ⟨j, Finset.mem_union.mpr ?_, ord.apply_symm_apply v⟩
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact Or.inl (mem_earlierNeighborFinset.mpr ⟨hlt, hj_adj.symm⟩)
    · exact Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hgt, hj_adj⟩)

private lemma card_laterNeighborFinset_le {V : Type*} {n : ℕ} (G : SimpleGraph V)
    [DecidableRel G.Adj] (ord : Fin n ≃ V) (i : Fin n) :
    #(laterNeighborFinset G ord i) ≤ n - 1 - i.val := by
  have hcard : #(laterNeighborFinset G ord i) ≤ #(Finset.range (n - 1 - i.val)) :=
    Finset.card_le_card_of_injOn (fun j : Fin n ↦ j.val - (i.val + 1))
      (fun j hj ↦ by
        have hlt : i.val < j.val := (Finset.mem_filter.mp hj).2.1
        have hjlt : j.val < n := j.isLt
        dsimp only
        exact Finset.mem_range.mpr (by omega))
      (fun j₁ hj₁ j₂ hj₂ heq ↦ by
        have hlt₁ : i.val < j₁.val := (Finset.mem_filter.mp hj₁).2.1
        have hlt₂ : i.val < j₂.val := (Finset.mem_filter.mp hj₂).2.1
        dsimp only at heq
        exact Fin.ext (by omega))
  simpa using hcard

private lemma two_mul_sum_range_add_one (t : ℕ) :
    2 * ∑ r ∈ Finset.range t, (r + 1) = t * (t + 1) := by
  induction t with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, Nat.mul_add, ih]
    ring

private lemma sum_saveIndicator_le_sub_two_of_const {V : Type*} {n k : ℕ} {G : SimpleGraph V}
    [DecidableRel G.Adj] {ord : Fin n ≃ V} {saveTarget : Fin n → Option (Fin n)}
    (hsched : G.IsWeakRemovalSchedule (fun _ ↦ k) ord saveTarget) (hn : 2 ≤ n) :
    ∑ i : Fin n, saveIndicator saveTarget i ≤ n - 2 := by
  have hn0 : 0 < n := by omega
  let i₀ : Fin n := ⟨0, hn0⟩
  let ilast : Fin n := ⟨n - 1, Nat.sub_lt hn0 Nat.one_pos⟩
  have hne : ilast ≠ i₀ := fun h ↦ by
    have hval := congrArg Fin.val h
    dsimp [i₀, ilast] at hval
    omega
  let rest : Finset (Fin n) := (Finset.univ.erase i₀).erase ilast
  have hilast_mem : ilast ∈ Finset.univ.erase i₀ :=
    Finset.mem_erase.mpr ⟨hne, Finset.mem_univ ilast⟩
  have hsum : ∑ i : Fin n, saveIndicator saveTarget i = ∑ i ∈ rest, saveIndicator saveTarget i := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀),
      ← Finset.add_sum_erase (Finset.univ.erase i₀) _ hilast_mem,
      saveIndicator_zero_eq_zero_of_const hsched hn0,
      saveIndicator_last_eq_zero hsched hn0, zero_add, zero_add]
  have hle_one : ∀ i ∈ rest, saveIndicator saveTarget i ≤ 1 := fun i _ ↦ by
    rw [saveIndicator_def]
    split_ifs <;> omega
  have hcard : #rest = n - 2 := by
    rw [Finset.card_erase_of_mem hilast_mem, Finset.card_erase_of_mem (Finset.mem_univ i₀),
      Finset.card_univ, Fintype.card_fin]
    omega
  calc ∑ i : Fin n, saveIndicator saveTarget i
      = ∑ i ∈ rest, saveIndicator saveTarget i := hsum
    _ ≤ ∑ _ ∈ rest, 1 := Finset.sum_le_sum hle_one
    _ = n - 2 := by simp [hcard]

/-- Bernshteyn and Lee's double-counting lower bound: for every finite `d`-regular simple graph `G`
on `n ≥ 2` vertices, $(d : \mathbb{R}) - \sqrt{2n} \le (\mathrm{wd}(G) : \mathbb{R})$. -/
theorem bernshteyn_lee_regular_lower_bound {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {d : ℕ} (hn : 2 ≤ Fintype.card V) (hreg : G.IsRegularOfDegree d) :
    (d : ℝ) - Real.sqrt (2 * (Fintype.card V : ℝ)) ≤ (G.weakDegeneracy : ℝ) := by
  let n : ℕ := Fintype.card V
  let k : ℕ := G.weakDegeneracy
  by_cases hdk : d ≤ k
  · have hcast : (d : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hdk
    have hsqrt : 0 ≤ Real.sqrt (2 * (n : ℝ)) := Real.sqrt_nonneg _
    linarith
  · have hkd : k < d := Nat.lt_of_not_ge hdk
    have hneV : Nonempty V := Fintype.card_pos_iff.mp (by omega)
    have hd_lt : d < n := by
      let v₀ : V := Classical.arbitrary V
      have hdeg := G.degree_lt_card_verts v₀
      rw [hreg v₀] at hdeg
      exact hdeg
    let t : ℕ := d - k
    have ht_le : t ≤ n - 1 := by omega
    obtain ⟨ord, saveTarget, hsched⟩ :=
      isWeaklyFDegenerate_iff_exists_weakRemovalSchedule.mp
        (isWeaklyDegenerate_iff.mp G.isWeaklyDegenerate_weakDegeneracy_of_finite)
    have hsaved_ge : ∀ i : Fin n, t - (n - 1 - i.val) ≤ savedCount saveTarget i := fun i ↦ by
      have hpart := card_earlierNeighborFinset_add_later_eq_degree G ord i
      rw [hreg (ord i)] at hpart
      have hlater := card_laterNeighborFinset_le G ord i
      obtain ⟨_, hearlier⟩ := card_earlierNeighborFinset_eq_sub_add_savedCount hsched i
      omega
    let emb : Fin t ↪ Fin n :=
      ⟨fun r ↦ ⟨n - t + r.val, by have := r.isLt; omega⟩, fun r₁ r₂ heq ↦ by
        have hval := congrArg Fin.val heq
        dsimp at hval
        exact Fin.ext (by omega)⟩
    have hsum_tail : ∑ r : Fin t, (r.val + 1) ≤ ∑ j : Fin n, savedCount saveTarget j := by
      calc ∑ r : Fin t, (r.val + 1)
          ≤ ∑ r : Fin t, savedCount saveTarget (emb r) := Finset.sum_le_sum fun r _ ↦ by
            have hr := hsaved_ge (emb r)
            have hrlt : r.val < t := r.isLt
            have hval : (emb r).val = n - t + r.val := rfl
            rw [hval] at hr
            omega
        _ = ∑ j ∈ Finset.univ.map emb, savedCount saveTarget j := (Finset.sum_map _ emb _).symm
        _ ≤ ∑ j : Fin n, savedCount saveTarget j :=
            Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _
    have hquad_nat : t ^ 2 ≤ 2 * n := by
      rw [Fin.sum_univ_eq_sum_range (fun r ↦ r + 1) t] at hsum_tail
      have h2 := two_mul_sum_range_add_one t
      have htot : ∑ j : Fin n, savedCount saveTarget j ≤ n - 2 := by
        rw [← sum_saveIndicator_eq_sum_savedCount]
        exact sum_saveIndicator_le_sub_two_of_const hsched hn
      have hlin : t * (t + 1) ≤ 2 * n := by omega
      have hsq : t ^ 2 ≤ t * (t + 1) := by nlinarith
      exact hsq.trans hlin
    have hsq_real : (t : ℝ) ^ 2 ≤ 2 * (n : ℝ) := by exact_mod_cast hquad_nat
    have hle_sqrt : (t : ℝ) ≤ Real.sqrt (2 * (n : ℝ)) := Real.le_sqrt_of_sq_le hsq_real
    have ht_real : (t : ℝ) = (d : ℝ) - (k : ℝ) := by
      dsimp [t]
      exact Nat.cast_sub hkd.le
    linarith

end BernshteynLeeBound

/-! ### 3. Suffix Sums, Step Drop, and Tight Regular Lower Bound -/

section SuffixSumLowerBound

/-- Total residual threshold sum $s_i = \sum_{j \ge i} f_i(v_j)$ on the remaining vertices right
before step `i` of a weak removal schedule `(ord, saveTarget)`. -/
def weakSuffixSum {V : Type*} {n : ℕ} (G : SimpleGraph V) [DecidableRel G.Adj] (f : V → ℕ)
    (ord : Fin n ≃ V) (saveTarget : Fin n → Option (Fin n)) (i : Fin n) : ℕ :=
  ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ i ≤ j), G.weakStepVal f ord saveTarget i j

/-- Definitional expansion of `weakSuffixSum`. -/
theorem weakSuffixSum_def {V : Type*} {n : ℕ} (G : SimpleGraph V) [DecidableRel G.Adj] (f : V → ℕ)
    (ord : Fin n ≃ V) (saveTarget : Fin n → Option (Fin n)) (i : Fin n) :
    weakSuffixSum G f ord saveTarget i =
      ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ i ≤ j), G.weakStepVal f ord saveTarget i j := rfl

@[simp, grind =]
theorem weakSuffixSum_zero {V : Type*} {n : ℕ} (G : SimpleGraph V) [DecidableRel G.Adj]
    (f : V → ℕ) (ord : Fin n ≃ V) (saveTarget : Fin n → Option (Fin n)) (hn : 0 < n) :
    weakSuffixSum G f ord saveTarget ⟨0, hn⟩ = ∑ j : Fin n, f (ord j) := by
  rw [weakSuffixSum_def, show (Finset.univ.filter fun j : Fin n ↦ (⟨0, hn⟩ : Fin n) ≤ j) =
    Finset.univ by ext j; simp [Fin.le_def]]
  exact Finset.sum_congr rfl fun j _ ↦ G.weakStepVal_zero f ord saveTarget hn j

/-- For a constant initial threshold `fun _ ↦ k`, the initial suffix sum equals `n * k`. -/
theorem weakSuffixSum_zero_const {V : Type*} {n k : ℕ} (G : SimpleGraph V) [DecidableRel G.Adj]
    (ord : Fin n ≃ V) (saveTarget : Fin n → Option (Fin n)) (hn : 0 < n) :
    weakSuffixSum G (fun _ ↦ k) ord saveTarget ⟨0, hn⟩ = n * k := by
  simp [weakSuffixSum_zero]

@[simp, grind =]
theorem weakSuffixSum_last {V : Type*} {n : ℕ} (G : SimpleGraph V) [DecidableRel G.Adj]
    (f : V → ℕ) (ord : Fin n ≃ V) (saveTarget : Fin n → Option (Fin n)) (hn : 0 < n) :
    weakSuffixSum G f ord saveTarget ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ =
      G.weakStepVal f ord saveTarget ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩
        ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ := by
  let ilast : Fin n := ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩
  have hfilter : (Finset.univ.filter fun j : Fin n ↦ ilast ≤ j) = {ilast} := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Fin.le_def,
      Fin.ext_iff, ilast]
    have hjlt : j.val < n := j.isLt
    omega
  rw [weakSuffixSum_def, hfilter, Finset.sum_singleton]

/-- Under a legal weak removal schedule, the diagonal residual threshold satisfies
`saveIndicator saveTarget i ≤ G.weakStepVal f ord saveTarget i i` at every step `i`. -/
theorem saveIndicator_le_weakStepVal_diag {V : Type*} {n : ℕ} {G : SimpleGraph V}
    [DecidableRel G.Adj] {f : V → ℕ} {ord : Fin n ≃ V} {saveTarget : Fin n → Option (Fin n)}
    (hsched : G.IsWeakRemovalSchedule f ord saveTarget) (i : Fin n) :
    saveIndicator saveTarget i ≤ G.weakStepVal f ord saveTarget i i := by
  have hi := (isWeakRemovalSchedule_def G f ord saveTarget ▸ hsched) i
  rw [saveIndicator_def]
  cases hs : saveTarget i with
  | none => simp
  | some w =>
    rw [hs] at hi
    simp only [Option.isSome_some, ↓reduceIte]
    have hlt := hi.2.2.1
    omega

private lemma weakStepVal_eq_succ_add_ite {V : Type*} {n : ℕ} {G : SimpleGraph V}
    [DecidableRel G.Adj] {f : V → ℕ} {ord : Fin n ≃ V} {saveTarget : Fin n → Option (Fin n)}
    (hsched : G.IsWeakRemovalSchedule f ord saveTarget) (i : Fin n) (hi : i.val + 1 < n)
    {j : Fin n} (hij : i < j) :
    G.weakStepVal f ord saveTarget i j =
      G.weakStepVal f ord saveTarget ⟨i.val + 1, hi⟩ j +
        if G.Adj (ord i) (ord j) ∧ saveTarget i ≠ some j then 1 else 0 := by
  let i' : Fin n := ⟨i.val + 1, hi⟩
  let S := Finset.univ.filter fun r : Fin n ↦
    r < i ∧ G.Adj (ord r) (ord j) ∧ saveTarget r ≠ some j
  let S' := Finset.univ.filter fun r : Fin n ↦
    r < i' ∧ G.Adj (ord r) (ord j) ∧ saveTarget r ≠ some j
  have hr_lt_iff : ∀ r : Fin n, r < i' ↔ r < i ∨ r = i := fun r ↦ by
    simp only [Fin.lt_def, Fin.ext_iff, i']
    omega
  rw [weakStepVal_def G f ord saveTarget i j, weakStepVal_def G f ord saveTarget i' j]
  change f (ord j) - #S = (f (ord j) - #S') + _
  split_ifs with hdec
  · have hS' : S' = insert i S := by
      ext r
      simp only [S, S', Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, hr_lt_iff]
      constructor
      · rintro ⟨hlt | rfl, hadj, hne⟩
        · exact Or.inr ⟨hlt, hadj, hne⟩
        · exact Or.inl rfl
      · rintro (rfl | ⟨hlt, hadj, hne⟩)
        · exact ⟨Or.inr rfl, hdec.1, hdec.2⟩
        · exact ⟨Or.inl hlt, hadj, hne⟩
    have hi_notMem : i ∉ S := fun hm ↦ lt_irrefl i (Finset.mem_filter.mp hm).2.1
    have hcard : #S' = #S + 1 := by rw [hS', Finset.card_insert_of_notMem hi_notMem]
    have h1 : 1 ≤ G.weakStepVal f ord saveTarget i j := by
      have hleg := (isWeakRemovalSchedule_def G f ord saveTarget ▸ hsched) i
      cases hs : saveTarget i with
      | none =>
        rw [hs] at hleg
        exact hleg hij hdec.1
      | some w =>
        rw [hs] at hleg
        exact hleg.2.2.2 hij (fun hjw ↦ hdec.2 (hs.trans (congrArg some hjw.symm))) hdec.1
    rw [weakStepVal_def] at h1
    change 1 ≤ f (ord j) - #S at h1
    omega
  · have hS' : S' = S := by
      ext r
      simp only [S, S', Finset.mem_filter, Finset.mem_univ, true_and, hr_lt_iff]
      constructor
      · rintro ⟨hlt | rfl, hadj, hne⟩
        · exact ⟨hlt, hadj, hne⟩
        · exact (hdec ⟨hadj, hne⟩).elim
      · exact fun ⟨hlt, hadj, hne⟩ ↦ ⟨Or.inl hlt, hadj, hne⟩
    rw [hS', add_zero]

private lemma card_decremented_add_saveIndicator_eq_later {V : Type*} {n : ℕ} {G : SimpleGraph V}
    [DecidableRel G.Adj] {f : V → ℕ} {ord : Fin n ≃ V} {saveTarget : Fin n → Option (Fin n)}
    (hsched : G.IsWeakRemovalSchedule f ord saveTarget) (i : Fin n) :
    #(Finset.univ.filter fun j : Fin n ↦
        i < j ∧ G.Adj (ord i) (ord j) ∧ saveTarget i ≠ some j) +
      saveIndicator saveTarget i = #(laterNeighborFinset G ord i) := by
  have hi := (isWeakRemovalSchedule_def G f ord saveTarget ▸ hsched) i
  rw [saveIndicator_def]
  cases hs : saveTarget i with
  | none =>
    simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte, add_zero, laterNeighborFinset]
    congr 1; ext j; simp
  | some w =>
    simp only [Option.isSome_some, ↓reduceIte]
    rw [hs] at hi
    have hw_mem : w ∈ laterNeighborFinset G ord i :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ w, hi.1, hi.2.1⟩
    have heq_erase : (Finset.univ.filter fun j : Fin n ↦
        i < j ∧ G.Adj (ord i) (ord j) ∧ some w ≠ some j) =
        (laterNeighborFinset G ord i).erase w := by
      ext j
      simp only [laterNeighborFinset, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_erase, ne_eq, Option.some.injEq]
      exact ⟨fun ⟨hlt, hadj, hne⟩ ↦ ⟨fun h ↦ hne h.symm, hlt, hadj⟩,
        fun ⟨hne, hlt, hadj⟩ ↦ ⟨hlt, hadj, fun h ↦ hne h.symm⟩⟩
    rw [heq_erase, Finset.card_erase_add_one hw_mem]

private lemma weakSuffixSum_step_nat {V : Type*} [Fintype V] {n : ℕ} {G : SimpleGraph V}
    [DecidableRel G.Adj] {f : V → ℕ} {ord : Fin n ≃ V} {saveTarget : Fin n → Option (Fin n)}
    (hsched : G.IsWeakRemovalSchedule f ord saveTarget) (i : Fin n) (hi : i.val + 1 < n) :
    weakSuffixSum G f ord saveTarget i + (f (ord i) - G.weakStepVal f ord saveTarget i i) +
        savedCount saveTarget i + saveIndicator saveTarget i =
      weakSuffixSum G f ord saveTarget ⟨i.val + 1, hi⟩ +
        G.weakStepVal f ord saveTarget i i + G.degree (ord i) := by
  let i' : Fin n := ⟨i.val + 1, hi⟩
  let tail := Finset.univ.filter fun j : Fin n ↦ i' ≤ j
  have hfilter : (Finset.univ.filter fun j : Fin n ↦ i ≤ j) = insert i tail := by
    ext j
    simp only [tail, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.le_def,
      Fin.ext_iff, i']
    omega
  have hi_notMem : i ∉ tail := by simp [tail, Fin.le_def, i']
  have htail_lt : ∀ j ∈ tail, i < j := fun j hj ↦ by
    have hle : i.val + 1 ≤ j.val := (Finset.mem_filter.mp hj).2
    exact Fin.lt_def.mpr (by omega)
  have hsum_tail : ∑ j ∈ tail, G.weakStepVal f ord saveTarget i j =
      weakSuffixSum G f ord saveTarget i' +
        #(Finset.univ.filter fun j : Fin n ↦
          i < j ∧ G.Adj (ord i) (ord j) ∧ saveTarget i ≠ some j) := by
    rw [Finset.sum_congr rfl fun j hj ↦ weakStepVal_eq_succ_add_ite hsched i hi (htail_lt j hj),
      Finset.sum_add_distrib, ← weakSuffixSum_def]
    congr 1
    rw [Finset.sum_boole, Nat.cast_id]
    congr 1; ext j
    simp only [tail, Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_def, Fin.lt_def, i']
    exact and_congr_left fun _ ↦ by omega
  have hsuf : weakSuffixSum G f ord saveTarget i =
      G.weakStepVal f ord saveTarget i i +
        (weakSuffixSum G f ord saveTarget ⟨i.val + 1, hi⟩ +
          #(Finset.univ.filter fun j : Fin n ↦
            i < j ∧ G.Adj (ord i) (ord j) ∧ saveTarget i ≠ some j)) := by
    rw [weakSuffixSum_def G f ord saveTarget i, hfilter, Finset.sum_insert hi_notMem, hsum_tail]
  have hdec := card_decremented_add_saveIndicator_eq_later hsched i
  have hdeg := card_earlierNeighborFinset_add_later_eq_degree G ord i
  obtain ⟨hw_le, hearlier⟩ := card_earlierNeighborFinset_eq_sub_add_savedCount hsched i
  omega

/-- Exact suffix-sum step-drop identity on a `d`-regular graph under a legal constant-`k` weak
removal schedule: for `i.val + 1 < n`,
$s_i - s_{i+1} = f_i(v_i) + d - (k - f_i(v_i) + y_i) - x_i$. -/
theorem weakSuffixSum_sub_succ_eq {V : Type*} [Fintype V] {n d k : ℕ} {G : SimpleGraph V}
    [DecidableRel G.Adj] {ord : Fin n ≃ V} {saveTarget : Fin n → Option (Fin n)}
    (hreg : G.IsRegularOfDegree d)
    (hsched : G.IsWeakRemovalSchedule (fun _ ↦ k) ord saveTarget)
    (i : Fin n) (hi : i.val + 1 < n) :
    (weakSuffixSum G (fun _ ↦ k) ord saveTarget i : ℝ) -
        (weakSuffixSum G (fun _ ↦ k) ord saveTarget ⟨i.val + 1, hi⟩ : ℝ) =
      (G.weakStepVal (fun _ ↦ k) ord saveTarget i i : ℝ) + (d : ℝ) -
        ((k : ℝ) - (G.weakStepVal (fun _ ↦ k) ord saveTarget i i : ℝ) +
          (savedCount saveTarget i : ℝ)) -
        (saveIndicator saveTarget i : ℝ) := by
  have hnat := weakSuffixSum_step_nat hsched i hi
  rw [hreg (ord i)] at hnat
  obtain ⟨hw_le, _⟩ := card_earlierNeighborFinset_eq_sub_add_savedCount hsched i
  have hcast : ((weakSuffixSum G (fun _ ↦ k) ord saveTarget i +
      (k - G.weakStepVal (fun _ ↦ k) ord saveTarget i i) +
      savedCount saveTarget i + saveIndicator saveTarget i : ℕ) : ℝ) =
      ((weakSuffixSum G (fun _ ↦ k) ord saveTarget ⟨i.val + 1, hi⟩ +
        G.weakStepVal (fun _ ↦ k) ord saveTarget i i + d : ℕ) : ℝ) := by
    exact_mod_cast hnat
  push_cast [Nat.cast_sub hw_le] at hcast
  linarith

/-- Step-drop lower bound on a `d`-regular graph when `k ≤ d / 2` and `i.val + 1 < n`:
$d/2 + x_i - y_i \le s_i - s_{i+1}$. -/
theorem weakSuffixSum_sub_succ_ge {V : Type*} [Fintype V] {n d k : ℕ} {G : SimpleGraph V}
    [DecidableRel G.Adj] {ord : Fin n ≃ V} {saveTarget : Fin n → Option (Fin n)}
    (hreg : G.IsRegularOfDegree d)
    (hsched : G.IsWeakRemovalSchedule (fun _ ↦ k) ord saveTarget)
    (hk : k ≤ d / 2) (i : Fin n) (hi : i.val + 1 < n) :
    (d : ℝ) / 2 + (saveIndicator saveTarget i : ℝ) - (savedCount saveTarget i : ℝ) ≤
      (weakSuffixSum G (fun _ ↦ k) ord saveTarget i : ℝ) -
        (weakSuffixSum G (fun _ ↦ k) ord saveTarget ⟨i.val + 1, hi⟩ : ℝ) := by
  rw [weakSuffixSum_sub_succ_eq hreg hsched i hi]
  have hw_ge : (saveIndicator saveTarget i : ℝ) ≤
      (G.weakStepVal (fun _ ↦ k) ord saveTarget i i : ℝ) :=
    Nat.cast_le.mpr (saveIndicator_le_weakStepVal_diag hsched i)
  have hk_real : 2 * (k : ℝ) ≤ (d : ℝ) := by exact_mod_cast (show 2 * k ≤ d by omega)
  linarith

/-- Terminal suffix-sum bound on a `d`-regular graph when `k ≤ d / 2` and `0 < n`: at the final
index `ilast = ⟨n - 1, _⟩`, $d/2 + x_{n-1} - y_{n-1} \le 0 \le s_{n-1}$. -/
theorem weakSuffixSum_last_ge {V : Type*} [Fintype V] {n d k : ℕ} {G : SimpleGraph V}
    [DecidableRel G.Adj] {ord : Fin n ≃ V} {saveTarget : Fin n → Option (Fin n)}
    (hreg : G.IsRegularOfDegree d)
    (hsched : G.IsWeakRemovalSchedule (fun _ ↦ k) ord saveTarget)
    (hk : k ≤ d / 2) (hn : 0 < n) :
    (d : ℝ) / 2 +
        (saveIndicator saveTarget ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ : ℝ) -
        (savedCount saveTarget ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ : ℝ) ≤ 0 ∧
      (0 : ℝ) ≤
        (weakSuffixSum G (fun _ ↦ k) ord saveTarget ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ : ℝ) := by
  let ilast : Fin n := ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩
  refine ⟨?_, Nat.cast_nonneg _⟩
  have hlater0 : #(laterNeighborFinset G ord ilast) = 0 :=
    Nat.eq_zero_of_le_zero ((card_laterNeighborFinset_le G ord ilast).trans (by simp [ilast]))
  have hpart := card_earlierNeighborFinset_add_later_eq_degree G ord ilast
  rw [hlater0, add_zero, hreg (ord ilast)] at hpart
  obtain ⟨hw_le, hearlier⟩ := card_earlierNeighborFinset_eq_sub_add_savedCount hsched ilast
  rw [hpart] at hearlier
  have hx_zero : saveIndicator saveTarget ilast = 0 := saveIndicator_last_eq_zero hsched hn
  have hy_nat : d + G.weakStepVal (fun _ ↦ k) ord saveTarget ilast ilast =
      k + savedCount saveTarget ilast := by omega
  have hy_real : (d : ℝ) + (G.weakStepVal (fun _ ↦ k) ord saveTarget ilast ilast : ℝ) =
      (k : ℝ) + (savedCount saveTarget ilast : ℝ) := by exact_mod_cast hy_nat
  have hw_nonneg : (0 : ℝ) ≤ (G.weakStepVal (fun _ ↦ k) ord saveTarget ilast ilast : ℝ) :=
    Nat.cast_nonneg _
  have hk_real : 2 * (k : ℝ) ≤ (d : ℝ) := by exact_mod_cast (show 2 * k ≤ d by omega)
  change (d : ℝ) / 2 + (saveIndicator saveTarget ilast : ℝ) -
    (savedCount saveTarget ilast : ℝ) ≤ 0
  rw [hx_zero, Nat.cast_zero]
  linarith

private lemma fin_sum_sub_add_last :
    ∀ (m : ℕ) (F : Fin (m + 1) → ℝ),
      (∑ j : Fin m, (F j.castSucc - F j.succ)) + F (Fin.last m) = F 0
  | 0, F => by simp
  | m + 1, F => by
    rw [Fin.sum_univ_castSucc]
    have ih := fin_sum_sub_add_last m (fun j ↦ F j.castSucc)
    simp only [Fin.succ_castSucc, Fin.succ_last, Fin.castSucc_zero, Nat.succ_eq_add_one] at ih ⊢
    linarith

/-- Every nonempty finite `d`-regular simple graph `G` with `1 ≤ d` has weak degeneracy at least
`d / 2 + 1`. -/
theorem weakDegeneracy_ge_of_isRegularOfDegree {V : Type*} [Fintype V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {d : ℕ} (hd : 1 ≤ d)
    (hreg : G.IsRegularOfDegree d) :
    d / 2 + 1 ≤ G.weakDegeneracy := by
  by_contra hnot
  let k : ℕ := G.weakDegeneracy
  have hk : k ≤ d / 2 := by omega
  let v₀ : V := Classical.arbitrary V
  have hk_pos : 1 ≤ k := by
    by_contra hk0
    have hk_eq : G.weakDegeneracy = 0 := by omega
    have hbot : G = ⊥ := weakDegeneracy_eq_zero_iff_of_finite.mp hk_eq
    have hpos : 0 < #(G.neighborFinset v₀) := by
      rw [G.card_neighborFinset_eq_degree, hreg v₀]
      exact hd
    obtain ⟨w, hw⟩ := Finset.card_pos.mp hpos
    have hadj : G.Adj v₀ w := (mem_neighborFinset G v₀ w).mp hw
    rw [hbot] at hadj
    exact hadj
  obtain ⟨n, ord, saveTarget, hsched⟩ :=
    isWeaklyFDegenerate_iff_exists_equiv_fin_weakRemovalSchedule.mp
      (isWeaklyDegenerate_iff.mp G.isWeaklyDegenerate_weakDegeneracy_of_finite)
  have hcard : n = Fintype.card V := by simpa [Fintype.card_fin] using Fintype.card_congr ord
  have hn2 : 2 ≤ n := by
    have hlt := G.degree_lt_card_verts v₀
    rw [hreg v₀, ← hcard] at hlt
    omega
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  let S : Fin (m + 2) → ℝ := fun i ↦ (weakSuffixSum G (fun _ ↦ k) ord saveTarget i : ℝ)
  let stepLower : Fin (m + 2) → ℝ := fun i ↦
    (d : ℝ) / 2 + (saveIndicator saveTarget i : ℝ) - (savedCount saveTarget i : ℝ)
  have h0_strict : stepLower 0 + 2 ≤ S 0 - S 1 := by
    have h1lt : (0 : Fin (m + 2)).val + 1 < m + 2 := by simp
    have h0_eq : (0 : Fin (m + 2)) = ⟨0, Nat.zero_lt_succ (m + 1)⟩ := rfl
    have h1_eq : (1 : Fin (m + 2)) = ⟨(0 : Fin (m + 2)).val + 1, h1lt⟩ := Fin.ext (by simp)
    dsimp [S, stepLower]
    rw [h1_eq, weakSuffixSum_sub_succ_eq hreg hsched 0 h1lt, h0_eq,
      G.weakStepVal_zero (fun _ ↦ k) ord saveTarget (Nat.zero_lt_succ (m + 1))
        ⟨0, Nat.zero_lt_succ (m + 1)⟩,
      saveIndicator_zero_eq_zero_of_const hsched (Nat.zero_lt_succ (m + 1))]
    have hk1_real : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk_pos
    have hk_real : 2 * (k : ℝ) ≤ (d : ℝ) := by exact_mod_cast (show 2 * k ≤ d by omega)
    simp only [Nat.cast_zero]
    linarith
  have hstep_ge : ∀ j : Fin (m + 1), stepLower j.castSucc ≤ S j.castSucc - S j.succ := fun j ↦ by
    have hjlt : j.castSucc.val + 1 < m + 2 := by
      simp only [Fin.val_castSucc]
      exact Nat.add_lt_add_right j.isLt 1
    have hsucc_eq : j.succ = ⟨j.castSucc.val + 1, hjlt⟩ := Fin.ext (by simp)
    dsimp [S, stepLower]
    rw [hsucc_eq]
    exact weakSuffixSum_sub_succ_ge hreg hsched hk j.castSucc hjlt
  have hsum_steps : (∑ j : Fin (m + 1), stepLower j.castSucc) + 2 ≤
      ∑ j : Fin (m + 1), (S j.castSucc - S j.succ) := by
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
    have htail : ∑ r : Fin m, stepLower r.succ.castSucc ≤
        ∑ r : Fin m, (S r.succ.castSucc - S r.succ.succ) :=
      Finset.sum_le_sum fun r _ ↦ hstep_ge r.succ
    have h0_cast : (0 : Fin (m + 1)).castSucc = (0 : Fin (m + 2)) := rfl
    have h0_succ : (0 : Fin (m + 1)).succ = (1 : Fin (m + 2)) := Fin.ext (by simp)
    rw [h0_cast, h0_succ]
    linarith
  have hlast_ge : stepLower (Fin.last (m + 1)) ≤ S (Fin.last (m + 1)) := by
    have hn0 : 0 < m + 2 := Nat.zero_lt_succ (m + 1)
    have hlast_eq : Fin.last (m + 1) = ⟨m + 2 - 1, Nat.sub_lt hn0 Nat.one_pos⟩ := rfl
    have hlast := weakSuffixSum_last_ge hreg hsched hk hn0
    dsimp [S, stepLower]
    rw [hlast_eq]
    linarith [hlast.1, hlast.2]
  have htel : (∑ i : Fin (m + 2), stepLower i) + 2 ≤ S 0 := by
    rw [Fin.sum_univ_castSucc, ← fin_sum_sub_add_last (m + 1) S]
    linarith
  have hsum_lower : ∑ i : Fin (m + 2), stepLower i = ((m + 2 : ℕ) : ℝ) * ((d : ℝ) / 2) := by
    have hxy : (∑ i : Fin (m + 2), (saveIndicator saveTarget i : ℝ)) =
        ∑ i : Fin (m + 2), (savedCount saveTarget i : ℝ) := by
      exact_mod_cast sum_saveIndicator_eq_sum_savedCount saveTarget
    simp only [stepLower, sub_eq_add_neg, Finset.sum_add_distrib, Finset.sum_neg_distrib,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    linarith
  have hS0 : S 0 = ((m + 2 : ℕ) : ℝ) * (k : ℝ) := by
    have h0_eq : (0 : Fin (m + 2)) = ⟨0, Nat.zero_lt_succ (m + 1)⟩ := rfl
    dsimp [S]
    rw [h0_eq, weakSuffixSum_zero_const G ord saveTarget (Nat.zero_lt_succ (m + 1)), Nat.cast_mul]
  have hk_le_half : ((m + 2 : ℕ) : ℝ) * (k : ℝ) ≤ ((m + 2 : ℕ) : ℝ) * ((d : ℝ) / 2) := by
    have hk_real : (k : ℝ) ≤ (d : ℝ) / 2 := by
      have : 2 * (k : ℝ) ≤ (d : ℝ) := by exact_mod_cast (show 2 * k ≤ d by omega)
      linarith
    exact mul_le_mul_of_nonneg_left hk_real (Nat.cast_nonneg (m + 2))
  linarith

end SuffixSumLowerBound

/-! ### 4. Boundary Behavior at `d = 0` -/

section ZeroRegularBoundary

/-- Every finite `0`-regular simple graph is edgeless and therefore has weak degeneracy `0`. -/
theorem weakDegeneracy_eq_zero_of_isRegularOfDegree_zero {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hreg : G.IsRegularOfDegree 0) :
    G.weakDegeneracy = 0 := by
  refine weakDegeneracy_eq_zero_iff_of_finite.mpr ?_
  ext u v
  simp only [bot_adj, iff_false]
  intro hadj
  have hpos : 0 < #(G.neighborFinset u) :=
    Finset.card_pos.mpr ⟨v, (mem_neighborFinset G u v).mpr hadj⟩
  rw [G.card_neighborFinset_eq_degree, hreg u] at hpos
  exact lt_irrefl 0 hpos

/-- Concrete `0`-regular two-vertex counterexample `(⊥ : SimpleGraph (Fin 2))` showing that the
formula `d / 2 + 1 ≤ G.weakDegeneracy` fails at `d = 0` even when `2 ≤ Fintype.card V`. -/
theorem not_weakDegeneracy_ge_at_zero_fin_two :
    (⊥ : SimpleGraph (Fin 2)).IsRegularOfDegree 0 ∧
      2 ≤ Fintype.card (Fin 2) ∧
      (⊥ : SimpleGraph (Fin 2)).weakDegeneracy = 0 ∧
      ¬ (0 / 2 + 1 ≤ (⊥ : SimpleGraph (Fin 2)).weakDegeneracy) :=
  ⟨bot_degree, by simp, weakDegeneracy_bot, by rw [weakDegeneracy_bot]; omega⟩

/-- No finite `0`-regular simple graph has weak degeneracy equal to `0 / 2 + 1 = 1`. -/
theorem not_exists_regular_zero_weakDegeneracy_eq_one :
    ¬ ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V) (_ : DecidableRel G.Adj),
      G.IsRegularOfDegree 0 ∧ G.weakDegeneracy = 0 / 2 + 1 := by
  rintro ⟨V, instFV, G, instDec, hreg, hwd⟩
  have h0 := @weakDegeneracy_eq_zero_of_isRegularOfDegree_zero V instFV G instDec hreg
  omega

end ZeroRegularBoundary

end Papers.arxiv_2309_12670
