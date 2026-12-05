module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zacharie Ales, Sourour Elloumi, "Compact
   MILP formulations for the $p$-center problem", arXiv:2302.04591,
   https://arxiv.org/abs/2302.04591, DOI: https://doi.org/10.1007/978-3-319-96151-4_2. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_04591.FormulationCP1

/-!
# Compact Formulation $(CP_2)$ and Linear Relaxation Comparison

Formalizes the second compact MILP formulation $(CP_2)$ of Ales and Elloumi, which replaces the
$K$ step variables $z^1, \dots, z^K$ of $(CP_1)$ with a single general integer radius-index
variable $r \in \{0, \dots, K\}$, establishes its validity as a formulation of the $p$-center
problem, formalizes the unit-step rank distance assumption ($D^0 = 0$, $D^k - D^{k-1} = 1$), and
proves that the linear relaxation of $(CP_1)$ is at least as tight as that of $(CP_2)$:
$v(\overline{CP_1}) \ge v(\overline{CP_2})$.

## Main declarations

* `CP2Point`: decision variables $(y, r)$ for $(CP_2)$ and its LP relaxation $\overline{CP_2}$.
* `IsFeasibleCP2LP`, `IsFeasibleCP2`, `optValCP2`, `optValCP2LP`: feasibility and optimal values
  of $(CP_2)$ and $\overline{CP_2}$.
* `optRadiusFromCP2`: optimal $p$-center radius recovered from $(CP_2)$ via $r \mapsto D^r$.
* `exists_feasibleCP2_of_feasibleCP1`, `exists_feasibleCP1_of_feasibleCP2`: bidirectional integer
  solution correspondence between $(CP_1)$ and $(CP_2)$.
* `optRadiusFromCP2_eq_optRadius`, `exists_optValCP2_eq_cast`: validity of $(CP_2)$ as a
  formulation of the $p$-center problem.
* `IsRankDistances`, `rankInstance`: unit-step rank distance assumption ($D^0 = 0$ and
  $D^k - D^{k-1} = 1$) and instance rank transformation.
* `feasibleCP2LP_of_feasibleCP1LP`, `optValCP2LP_le_optValCP1LP`: LP relaxation comparison
  $v(\overline{CP_2}) \le v(\overline{CP_1})$ under `IsRankDistances`.
-/

namespace Papers.arxiv_2302_04591

@[expose] public section

/-! ### Decision Variables and Feasibility for Formulation $(CP_2)$ -/

/-- Decision variables $(y, r)$ for the compact MILP formulation $(CP_2)$, where
$y_j$ ($j \in \mathcal{M}$) indicates whether facility $j$ is open and $r \in [0, K]$
indexes the radius $D^r$. -/
@[ext]
structure CP2Point (κ : Type*) where
  /-- Facility opening variables $y_j$ ($j \in \mathcal{M}$). -/
  y : κ → ℝ
  /-- Radius index variable $r \in [0, K]$. -/
  r : ℝ

/-- Embeds a `CP2Point` into the flat coordinate space `κ ⊕ Unit → ℝ`. -/
def CP2Point.toVec {κ : Type*} (sol : CP2Point κ) : κ ⊕ Unit → ℝ
  | Sum.inl j => sol.y j
  | Sum.inr () => sol.r

section FormulationCP2

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- Linear programming relaxation feasibility for $(CP_2)$. -/
noncomputable def IsFeasibleCP2LP (I : PCenterInstance ι κ) [Nonempty ι] [Nonempty κ]
    (sol : CP2Point κ) : Prop :=
  (∀ j : κ, 0 ≤ sol.y j ∧ sol.y j ≤ 1) ∧
  (0 ≤ sol.r ∧ sol.r ≤ (numDistinctSteps I : ℝ)) ∧
  (1 ≤ ∑ j : κ, sol.y j) ∧
  (∑ j : κ, sol.y j ≤ (I.p : ℝ)) ∧
  (∀ (i : ι) (k : Fin (numDistinctSteps I)), k ∈ activeIndices I i →
    ((k.val + 1 : ℕ) : ℝ) ≤
      sol.r + ((k.val + 1 : ℕ) : ℝ) * ∑ j ∈ nearFacilities I i k, sol.y j)

/-- Integer feasibility for $(CP_2)$: LP feasibility together with $y_j \in \{0, 1\}$ and
$r \in \{0, \dots, K\}$. -/
noncomputable def IsFeasibleCP2 (I : PCenterInstance ι κ) [Nonempty ι] [Nonempty κ]
    (sol : CP2Point κ) : Prop :=
  IsFeasibleCP2LP I sol ∧
  (∀ j : κ, sol.y j ∈ ({0, 1} : Set ℝ)) ∧
  (∃ m : Fin (numDistinctSteps I + 1), sol.r = (m.val : ℝ))

/-- Optimal MILP objective value $v(CP_2)$ (the optimal radius index). -/
noncomputable def optValCP2 (I : PCenterInstance ι κ) [Nonempty ι] [Nonempty κ] : ℝ :=
  sInf {v | ∃ sol, IsFeasibleCP2 I sol ∧ sol.r = v}

/-- Optimal LP relaxation value $v(\overline{CP_2})$. -/
noncomputable def optValCP2LP (I : PCenterInstance ι κ) [Nonempty ι] [Nonempty κ] : ℝ :=
  sInf {v | ∃ sol, IsFeasibleCP2LP I sol ∧ sol.r = v}

/-- Optimal $p$-center radius $D^r$ recovered from integer feasible solutions of $(CP_2)$. -/
noncomputable def optRadiusFromCP2 (I : PCenterInstance ι κ) [Nonempty ι] [Nonempty κ] : ℝ :=
  sInf {R | ∃ (sol : CP2Point κ) (m : Fin (numDistinctSteps I + 1)),
    IsFeasibleCP2 I sol ∧ sol.r = (m.val : ℝ) ∧ sortedDist I m = R}

lemma isFeasibleCP2LP_iff (I : PCenterInstance ι κ) [Nonempty ι] [Nonempty κ]
    (sol : CP2Point κ) :
    IsFeasibleCP2LP I sol ↔
      (∀ j : κ, 0 ≤ sol.y j ∧ sol.y j ≤ 1) ∧
      (0 ≤ sol.r ∧ sol.r ≤ (numDistinctSteps I : ℝ)) ∧
      (1 ≤ ∑ j : κ, sol.y j) ∧
      (∑ j : κ, sol.y j ≤ (I.p : ℝ)) ∧
      (∀ (i : ι) (k : Fin (numDistinctSteps I)), k ∈ activeIndices I i →
        ((k.val + 1 : ℕ) : ℝ) ≤
          sol.r + ((k.val + 1 : ℕ) : ℝ) * ∑ j ∈ nearFacilities I i k, sol.y j) :=
  Iff.rfl

lemma isFeasibleCP2_iff (I : PCenterInstance ι κ) [Nonempty ι] [Nonempty κ]
    (sol : CP2Point κ) :
    IsFeasibleCP2 I sol ↔
      IsFeasibleCP2LP I sol ∧
      (∀ j : κ, sol.y j ∈ ({0, 1} : Set ℝ)) ∧
      (∃ m : Fin (numDistinctSteps I + 1), sol.r = (m.val : ℝ)) :=
  Iff.rfl

lemma optValCP2_def (I : PCenterInstance ι κ) [Nonempty ι] [Nonempty κ] :
    optValCP2 I = sInf {v | ∃ sol, IsFeasibleCP2 I sol ∧ sol.r = v} :=
  rfl

lemma optValCP2LP_def (I : PCenterInstance ι κ) [Nonempty ι] [Nonempty κ] :
    optValCP2LP I = sInf {v | ∃ sol, IsFeasibleCP2LP I sol ∧ sol.r = v} :=
  rfl

lemma optRadiusFromCP2_def (I : PCenterInstance ι κ) [Nonempty ι] [Nonempty κ] :
    optRadiusFromCP2 I =
      sInf {R | ∃ (sol : CP2Point κ) (m : Fin (numDistinctSteps I + 1)),
        IsFeasibleCP2 I sol ∧ sol.r = (m.val : ℝ) ∧ sortedDist I m = R} :=
  rfl

/-! ### Validity of Formulation $(CP_2)$ -/

private lemma card_fin_filter_lt {n : ℕ} (m : ℕ) (hm : m ≤ n) :
    (Finset.univ.filter (fun q : Fin n ↦ q.val < m)).card = m := by
  induction m with
  | zero =>
    have hemp : Finset.univ.filter (fun q : Fin n ↦ q.val < 0) = ∅ := by ext q; simp
    rw [hemp, Finset.card_empty]
  | succ m ih =>
    let em : Fin n := ⟨m, hm⟩
    have hsplit :
        Finset.univ.filter (fun q : Fin n ↦ q.val < m + 1) =
        insert em (Finset.univ.filter (fun q : Fin n ↦ q.val < m)) := by
      ext q
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff, em]
      omega
    have hnotmem : em ∉ Finset.univ.filter (fun q : Fin n ↦ q.val < m) := by simp [em]
    rw [hsplit, Finset.card_insert_of_notMem hnotmem, ih (Nat.le_of_succ_le hm)]

private lemma card_fin_filter_le {n : ℕ} (k : Fin n) :
    (Finset.univ.filter (fun q : Fin n ↦ q.val ≤ k.val)).card = k.val + 1 := by
  have heq :
      Finset.univ.filter (fun q : Fin n ↦ q.val ≤ k.val) =
      Finset.univ.filter (fun q : Fin n ↦ q.val < k.val + 1) := by
    ext q
    simp
  rw [heq]
  exact card_fin_filter_lt (k.val + 1) k.isLt

/-- Every integer feasible solution $(\tilde y, \tilde z)$ of $(CP_1)$ maps to an integer
feasible solution $(\overline y, \overline r) = (\tilde y, \sum_{k=1}^K \tilde z^k)$ of $(CP_2)$
yielding the same radius $D^{\overline r}$. -/
theorem exists_feasibleCP2_of_feasibleCP1 (I : PCenterInstance ι κ) [Nonempty ι] [Nonempty κ]
    {sol : P2Point κ (numDistinctSteps I)} (hsol : IsFeasibleCP1 I sol) :
    ∃ (sol' : CP2Point κ) (m : Fin (numDistinctSteps I + 1)),
      IsFeasibleCP2 I sol' ∧
      sol'.y = sol.y ∧
      sol'.r = (m.val : ℝ) ∧
      sortedDist I m = objP2 I sol := by
  classical
  rcases hsol with ⟨hlp, hy_bin, hz_bin⟩
  rcases hlp with ⟨hy_bnd, hz_bin_bnd, hsum1, hsump, hord, hact⟩
  let ones : Finset (Fin (numDistinctSteps I)) :=
    Finset.univ.filter (fun k : Fin (numDistinctSteps I) ↦ sol.z k = 1)
  have hm_lt : ones.card < numDistinctSteps I + 1 :=
    Nat.lt_succ_of_le (by simpa using Finset.card_le_univ ones)
  let m : Fin (numDistinctSteps I + 1) := ⟨ones.card, hm_lt⟩
  have hsum_z : ∑ k : Fin (numDistinctSteps I), sol.z k = (m.val : ℝ) := by
    have heq : (ones.card : ℝ) = ∑ k : Fin (numDistinctSteps I), sol.z k := by
      rw [← Finset.sum_boole]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rcases hz_bin k with hz0 | hz1
      · simp [hz0]
      · rw [Set.mem_singleton_iff] at hz1
        simp [hz1]
    exact heq.symm
  let sol' : CP2Point κ := { y := sol.y, r := ∑ k : Fin (numDistinctSteps I), sol.z k }
  have hr_bnd : 0 ≤ sol'.r ∧ sol'.r ≤ (numDistinctSteps I : ℝ) := by
    dsimp [sol']
    constructor
    · exact Finset.sum_nonneg fun k _ ↦ (hz_bin_bnd k).1
    · calc
        ∑ k : Fin (numDistinctSteps I), sol.z k ≤
            ∑ _ : Fin (numDistinctSteps I), (1 : ℝ) :=
          Finset.sum_le_sum fun k _ ↦ (hz_bin_bnd k).2
        _ = (numDistinctSteps I : ℝ) := by simp
  have hcov' : ∀ (i : ι) (k : Fin (numDistinctSteps I)), k ∈ activeIndices I i →
      ((k.val + 1 : ℕ) : ℝ) ≤
        sol'.r + ((k.val + 1 : ℕ) : ℝ) * ∑ j ∈ nearFacilities I i k, sol'.y j := by
    intro i k hk
    have hk_pos : (0 : ℝ) ≤ ((k.val + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
    rcases hz_bin k with hzk0 | hzk1
    · have hcov := hact i k hk
      rw [hzk0, zero_add] at hcov
      have hmul : ((k.val + 1 : ℕ) : ℝ) * 1 ≤
          ((k.val + 1 : ℕ) : ℝ) * ∑ j ∈ nearFacilities I i k, sol.y j :=
        mul_le_mul_of_nonneg_left hcov hk_pos
      linarith [hr_bnd.1]
    · rw [Set.mem_singleton_iff] at hzk1
      have hsub : Finset.univ.filter (fun q : Fin (numDistinctSteps I) ↦ q.val ≤ k.val) ⊆
          ones := by
        intro q hq
        have hqle : q ≤ k := Fin.le_def.mpr (Finset.mem_filter.mp hq).2
        have hzq1 : 1 ≤ sol.z q := hzk1 ▸ hord.antitone hqle
        have hzq_eq : sol.z q = 1 := le_antisymm (hz_bin_bnd q).2 hzq1
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ q, hzq_eq⟩
      have hcard_le : k.val + 1 ≤ ones.card := by
        rw [← card_fin_filter_le k]
        exact Finset.card_le_card hsub
      have hle_r : ((k.val + 1 : ℕ) : ℝ) ≤ sol'.r := by
        dsimp [sol']
        rw [hsum_z]
        exact_mod_cast hcard_le
      have hnonneg :
          0 ≤ ((k.val + 1 : ℕ) : ℝ) * ∑ j ∈ nearFacilities I i k, sol.y j :=
        mul_nonneg hk_pos (Finset.sum_nonneg fun j _ ↦ (hy_bnd j).1)
      linarith
  have hobj_eq : sortedDist I m = objP2 I sol := by
    have hones_eq :
        ones = Finset.univ.filter (fun q : Fin (numDistinctSteps I) ↦ q.val < m.val) := by
      ext q
      simp only [ones, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro hzq1
        by_contra hnot
        have hmq : ones.card ≤ q.val := Nat.not_lt.mp hnot
        have hsub : Finset.univ.filter (fun p : Fin (numDistinctSteps I) ↦ p.val ≤ q.val) ⊆
            ones := by
          intro p hp
          have hpq : p ≤ q := Fin.le_def.mpr (Finset.mem_filter.mp hp).2
          have hzp1 : 1 ≤ sol.z p := hzq1 ▸ hord.antitone hpq
          exact Finset.mem_filter.mpr
            ⟨Finset.mem_univ p, le_antisymm (hz_bin_bnd p).2 hzp1⟩
        have hle := Finset.card_le_card hsub
        rw [card_fin_filter_le q] at hle
        omega
      · intro hqlt
        have hqlt' : q.val < ones.card := hqlt
        by_contra hzq_ne1
        have hzq0 : sol.z q = 0 := (hz_bin q).resolve_right (by simpa using hzq_ne1)
        have hsub : ones ⊆
            Finset.univ.filter (fun p : Fin (numDistinctSteps I) ↦ p.val < q.val) := by
          intro p hp
          have hzp1 : sol.z p = 1 := (Finset.mem_filter.mp hp).2
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ p, ?_⟩
          by_contra hqp
          have hle : q ≤ p := Fin.le_def.mpr (Nat.not_lt.mp hqp)
          have hle_z : sol.z p ≤ sol.z q := hord.antitone hle
          linarith
        have hle := Finset.card_le_card hsub
        rw [card_fin_filter_lt q.val (Nat.le_of_lt q.isLt)] at hle
        omega
    rw [← telescope_sortedDist I m, objP2_def]
    congr 1
    calc
      (∑ k ∈ Finset.univ.filter (fun k : Fin (numDistinctSteps I) ↦ k.val < m.val),
        (sortedDist I k.succ - sortedDist I k.castSucc))
          = ∑ k ∈ ones, (sortedDist I k.succ - sortedDist I k.castSucc) := by rw [← hones_eq]
      _ = ∑ k : Fin (numDistinctSteps I),
            if sol.z k = 1 then (sortedDist I k.succ - sortedDist I k.castSucc) else 0 := by
          rw [Finset.sum_filter]
      _ = ∑ k : Fin (numDistinctSteps I),
            (sortedDist I k.succ - sortedDist I k.castSucc) * sol.z k := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rcases hz_bin k with hz0 | hz1
          · simp [hz0]
          · rw [Set.mem_singleton_iff] at hz1
            simp [hz1]
  refine ⟨sol', m, ⟨⟨hy_bnd, hr_bnd, hsum1, hsump, hcov'⟩, hy_bin, ⟨m, hsum_z⟩⟩,
    rfl, hsum_z, hobj_eq⟩

/-- Conversely, every integer feasible solution $(\tilde y, \tilde r)$ of $(CP_2)$ with
$\tilde r = m \in \{0, \dots, K\}$ maps to an integer feasible solution $(\overline y, \overline z)$
of $(CP_1)$ with $\overline y = \tilde y$ and $\overline z^k = \mathbf{1}_{k \le m}$, achieving
objective value $D^m$. -/
theorem exists_feasibleCP1_of_feasibleCP2 (I : PCenterInstance ι κ) [Nonempty ι] [Nonempty κ]
    {sol : CP2Point κ} (hsol : IsFeasibleCP2 I sol) :
    ∃ (sol' : P2Point κ (numDistinctSteps I)) (m : Fin (numDistinctSteps I + 1)),
      IsFeasibleCP1 I sol' ∧
      sol'.y = sol.y ∧
      sol.r = (m.val : ℝ) ∧
      objP2 I sol' = sortedDist I m := by
  classical
  rcases hsol with ⟨⟨hy_bnd, _, hsum1, hsump, hact⟩, hy_bin, ⟨m, hrm⟩⟩
  let sol' : P2Point κ (numDistinctSteps I) :=
    { y := sol.y
      z := fun k ↦ if k.val < m.val then 1 else 0 }
  have hz_bnd : ∀ k : Fin (numDistinctSteps I), 0 ≤ sol'.z k ∧ sol'.z k ≤ 1 := by
    intro k; dsimp [sol']; split_ifs <;> norm_num
  have hz_bin : ∀ k : Fin (numDistinctSteps I), sol'.z k ∈ ({0, 1} : Set ℝ) := by
    intro k; dsimp [sol']; split_ifs <;> simp
  have hz_ord : IsZOrdered sol'.z := by
    intro k hk
    dsimp [sol']
    split_ifs with h1 h2 h2
    · exact le_rfl
    · omega
    · exact zero_le_one
    · exact le_rfl
  have hcov' : ∀ (i : ι) (k : Fin (numDistinctSteps I)), k ∈ activeIndices I i →
      1 ≤ sol'.z k + ∑ j ∈ nearFacilities I i k, sol'.y j := by
    intro i k hk
    by_cases hkm : k.val < m.val
    · have hzk : sol'.z k = 1 := by simp [sol', hkm]
      have hnonneg : 0 ≤ ∑ j ∈ nearFacilities I i k, sol.y j :=
        Finset.sum_nonneg fun j _ ↦ (hy_bnd j).1
      dsimp [sol']
      linarith
    · have hmk : m.val ≤ k.val := Nat.not_lt.mp hkm
      have hcon := hact i k hk
      rw [hrm] at hcon
      have hk_pos : (0 : ℝ) < ((k.val + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos _)
      have hrm_lt : (m.val : ℝ) < ((k.val + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.lt_succ_of_le hmk
      have hsum_pos : 0 < ∑ j ∈ nearFacilities I i k, sol.y j := by
        by_contra hnot
        have hle0 : ∑ j ∈ nearFacilities I i k, sol.y j ≤ 0 := not_lt.mp hnot
        have hmul0 : ((k.val + 1 : ℕ) : ℝ) * ∑ j ∈ nearFacilities I i k, sol.y j ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos hk_pos.le hle0
        linarith
      have hex : ∃ j ∈ nearFacilities I i k, sol.y j ≠ 0 := by
        by_contra hall
        push Not at hall
        rw [Finset.sum_eq_zero hall] at hsum_pos
        exact lt_irrefl 0 hsum_pos
      obtain ⟨j₀, hj₀, hyj₀_ne⟩ := hex
      have hyj₀ : sol.y j₀ = 1 := (hy_bin j₀).resolve_left hyj₀_ne
      have hle_sum : 1 ≤ ∑ j ∈ nearFacilities I i k, sol.y j := by
        rw [← hyj₀]
        exact Finset.single_le_sum (fun j _ ↦ (hy_bnd j).1) hj₀
      have hzk0 : sol'.z k = 0 := by simp [sol', hkm]
      dsimp [sol']
      linarith
  have hobj_eq : objP2 I sol' = sortedDist I m := by
    rw [objP2_def, ← telescope_sortedDist I m]
    congr 1
    calc
      (∑ k : Fin (numDistinctSteps I),
        (sortedDist I k.succ - sortedDist I k.castSucc) * sol'.z k)
          = ∑ k : Fin (numDistinctSteps I),
              if k.val < m.val then (sortedDist I k.succ - sortedDist I k.castSucc) else 0 := by
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            dsimp [sol']
            split_ifs <;> ring
      _ = ∑ k ∈ Finset.univ.filter (fun k : Fin (numDistinctSteps I) ↦ k.val < m.val),
            (sortedDist I k.succ - sortedDist I k.castSucc) := by
          rw [Finset.sum_filter]
  refine ⟨sol', m, ⟨⟨hy_bnd, hz_bnd, hsum1, hsump, hz_ord, hcov'⟩, hy_bin, hz_bin⟩,
    rfl, hrm, hobj_eq⟩

/-- Formulation $(CP_2)$ is a valid MILP formulation of the $p$-center problem: the optimal
radius recovered from $(CP_2)$ equals $v^*(P)$. -/
theorem optRadiusFromCP2_eq_optRadius (I : PCenterInstance ι κ) [Nonempty ι] [Nonempty κ]
    (hp : 1 ≤ I.p) :
    optRadiusFromCP2 I = optRadius I := by
  obtain ⟨S₀, hS₀, hcard₀, _⟩ := exists_opt_facilitySet I hp
  obtain ⟨solP2, hfeasP2, _⟩ := exists_feasibleP2Prime_of_facilitySet I hS₀ hcard₀
  have hfeasCP1 : IsFeasibleCP1 I solP2 :=
    (isFeasibleCP1_iff_isFeasibleP2Prime I solP2).mpr hfeasP2
  obtain ⟨sol₀, m₀, hfeasCP2₀, _, hrm₀, _⟩ := exists_feasibleCP2_of_feasibleCP1 I hfeasCP1
  have hne : {R | ∃ (sol : CP2Point κ) (m : Fin (numDistinctSteps I + 1)),
      IsFeasibleCP2 I sol ∧ sol.r = (m.val : ℝ) ∧ sortedDist I m = R}.Nonempty :=
    ⟨sortedDist I m₀, ⟨sol₀, m₀, hfeasCP2₀, hrm₀, rfl⟩⟩
  have hbdd : BddBelow {R | ∃ (sol : CP2Point κ) (m : Fin (numDistinctSteps I + 1)),
      IsFeasibleCP2 I sol ∧ sol.r = (m.val : ℝ) ∧ sortedDist I m = R} := by
    refine ⟨sortedDist I 0, ?_⟩
    rintro _ ⟨_, m, _, _, rfl⟩
    exact (sortedDist I).monotone (Fin.zero_le m)
  apply le_antisymm
  · rw [← optValCP1_eq_optRadius I hp, optValCP1_def, optRadiusFromCP2_def]
    refine le_csInf ?_ ?_
    · exact ⟨objP2 I solP2, ⟨solP2, hfeasCP1, rfl⟩⟩
    · rintro _ ⟨sol, hcp1, rfl⟩
      obtain ⟨sol', m, hcp2, _, hrm, hobj⟩ := exists_feasibleCP2_of_feasibleCP1 I hcp1
      exact (csInf_le hbdd ⟨sol', m, hcp2, hrm, rfl⟩).trans hobj.le
  · rw [← optValCP1_eq_optRadius I hp, optValCP1_def, optRadiusFromCP2_def]
    refine le_csInf hne ?_
    rintro _ ⟨sol, m, hcp2, hrm, rfl⟩
    obtain ⟨sol', m', hcp1, _, hrm', hobj⟩ := exists_feasibleCP1_of_feasibleCP2 I hcp2
    have hm_eq : m' = m := by
      have hcast : (m'.val : ℝ) = (m.val : ℝ) := hrm'.symm.trans hrm
      exact Fin.ext (by exact_mod_cast hcast)
    have hbdd1 : BddBelow {r | ∃ s, IsFeasibleCP1 I s ∧ objP2 I s = r} := by
      refine ⟨sortedDist I 0, ?_⟩
      rintro _ ⟨s, hs, rfl⟩
      exact objP2_ge_sortedDist_zero I ((isFeasibleCP1LP_iff_isFeasibleP2PrimeLP I s).mp hs.1).1
    rw [← hm_eq, ← hobj]
    exact csInf_le hbdd1 ⟨sol', hcp1, rfl⟩

/-- Formulation $(CP_2)$ attains an optimal radius index $r^* = m^*$ such that
$D^{m^*} = v^*(P)$. -/
theorem exists_optValCP2_eq_cast (I : PCenterInstance ι κ) [Nonempty ι] [Nonempty κ]
    (hp : 1 ≤ I.p) :
    ∃ m : Fin (numDistinctSteps I + 1),
      optValCP2 I = (m.val : ℝ) ∧ sortedDist I m = optRadius I := by
  obtain ⟨S₀, hS₀, hcard₀, hrad₀⟩ := exists_opt_facilitySet I hp
  obtain ⟨solP2, hfeasP2, hobjP2⟩ := exists_feasibleP2Prime_of_facilitySet I hS₀ hcard₀
  have hfeasCP1 : IsFeasibleCP1 I solP2 :=
    (isFeasibleCP1_iff_isFeasibleP2Prime I solP2).mpr hfeasP2
  obtain ⟨sol₀, m₀, hfeasCP2₀, _, hrm₀, hdist₀⟩ := exists_feasibleCP2_of_feasibleCP1 I hfeasCP1
  have hdist₀_opt : sortedDist I m₀ = optRadius I := hdist₀.trans (hobjP2.trans hrad₀)
  have hne : {v | ∃ sol, IsFeasibleCP2 I sol ∧ sol.r = v}.Nonempty :=
    ⟨(m₀.val : ℝ), ⟨sol₀, hfeasCP2₀, hrm₀⟩⟩
  have hbdd : BddBelow {v | ∃ sol, IsFeasibleCP2 I sol ∧ sol.r = v} := by
    refine ⟨0, ?_⟩
    rintro _ ⟨sol, hcp2, rfl⟩
    exact hcp2.1.2.1.1
  refine ⟨m₀, le_antisymm (csInf_le hbdd ⟨sol₀, hfeasCP2₀, hrm₀⟩) ?_, hdist₀_opt⟩
  refine le_csInf hne ?_
  rintro _ ⟨sol, hcp2, rfl⟩
  obtain ⟨sol', m', hcp1, _, hrm', hobj'⟩ := exists_feasibleCP1_of_feasibleCP2 I hcp2
  have hle_opt : optRadius I ≤ sortedDist I m' := by
    rw [← optValCP1_eq_optRadius I hp, optValCP1_def, ← hobj']
    refine csInf_le ?_ ⟨sol', hcp1, rfl⟩
    refine ⟨sortedDist I 0, ?_⟩
    rintro _ ⟨s, hs, rfl⟩
    exact objP2_ge_sortedDist_zero I ((isFeasibleCP1LP_iff_isFeasibleP2PrimeLP I s).mp hs.1).1
  rw [← hdist₀_opt] at hle_opt
  have hm_le : m₀ ≤ m' := (sortedDist I).le_iff_le.mp hle_opt
  rw [hrm']
  exact_mod_cast hm_le

lemma optValCP2LP_le_optValCP2 (I : PCenterInstance ι κ) [Nonempty ι] [Nonempty κ]
    (hp : 1 ≤ I.p) :
    optValCP2LP I ≤ optValCP2 I := by
  obtain ⟨S₀, hS₀, hcard₀, _⟩ := exists_opt_facilitySet I hp
  obtain ⟨solP2, hfeasP2, _⟩ := exists_feasibleP2Prime_of_facilitySet I hS₀ hcard₀
  obtain ⟨sol₀, _, hfeasCP2₀, _, _, _⟩ :=
    exists_feasibleCP2_of_feasibleCP1 I ((isFeasibleCP1_iff_isFeasibleP2Prime I solP2).mpr hfeasP2)
  refine csInf_le_csInf ⟨0, ?_⟩ ⟨sol₀.r, ⟨sol₀, hfeasCP2₀, rfl⟩⟩ ?_
  · rintro _ ⟨sol, hlp, rfl⟩
    exact hlp.2.1.1
  · rintro v ⟨sol, hcp2, rfl⟩
    exact ⟨sol, hcp2.1, rfl⟩

/-! ### Unit-Step Rank Distance Assumption and LP Relaxation Comparison -/

/-- Unit-step rank distance assumption (Assumption 1): $D^0 = 0$ and $D^k - D^{k-1} = 1$ for
every $k \in \mathcal{K}$, so $D^k = k$ for all $k \in \{0, \dots, K\}$. -/
def IsRankDistances (I : PCenterInstance ι κ) [Nonempty ι] [Nonempty κ] : Prop :=
  sortedDist I 0 = 0 ∧
  ∀ k : Fin (numDistinctSteps I), sortedDist I k.succ - sortedDist I k.castSucc = 1

lemma isRankDistances_iff (I : PCenterInstance ι κ) [Nonempty ι] [Nonempty κ] :
    IsRankDistances I ↔
      sortedDist I 0 = 0 ∧
      ∀ k : Fin (numDistinctSteps I), sortedDist I k.succ - sortedDist I k.castSucc = 1 :=
  Iff.rfl

/-- Under `IsRankDistances`, each sorted distinct distance $D^m$ equals its rank
$(m : \mathbb{R})$. -/
lemma IsRankDistances.sortedDist_eq_cast {I : PCenterInstance ι κ} [Nonempty ι] [Nonempty κ]
    (hrank : IsRankDistances I) (m : Fin (numDistinctSteps I + 1)) :
    sortedDist I m = (m.val : ℝ) := by
  rw [← telescope_sortedDist I m, hrank.1, zero_add]
  have hcongr :
      (∑ k ∈ Finset.univ.filter (fun k : Fin (numDistinctSteps I) ↦ k.val < m.val),
        (sortedDist I k.succ - sortedDist I k.castSucc)) =
      ∑ _ ∈ Finset.univ.filter (fun k : Fin (numDistinctSteps I) ↦ k.val < m.val), (1 : ℝ) :=
    Finset.sum_congr rfl fun k _ ↦ hrank.2 k
  rw [hcongr, Finset.sum_const, nsmul_eq_mul, mul_one]
  exact congrArg Nat.cast (card_fin_filter_lt m.val (Nat.le_of_lt_succ m.isLt))

/-- Under `IsRankDistances`, the objective of $(P_2)$ and $(CP_1)$ simplifies to
$\sum_{k=1}^K z^k$. -/
lemma IsRankDistances.objP2_eq_sum {I : PCenterInstance ι κ} [Nonempty ι] [Nonempty κ]
    (hrank : IsRankDistances I) (sol : P2Point κ (numDistinctSteps I)) :
    objP2 I sol = ∑ k : Fin (numDistinctSteps I), sol.z k := by
  rw [objP2_def, hrank.1, zero_add]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [hrank.2 k, one_mul]

/-- Under `IsRankDistances`, $(CP_1)$ and $(CP_2)$ share the exact same optimal value
$v(CP_2) = v(CP_1) = v^*(P)$ (the rank of the optimal radius). -/
theorem IsRankDistances.optValCP2_eq_optRadius {I : PCenterInstance ι κ} [Nonempty ι] [Nonempty κ]
    (hrank : IsRankDistances I) (hp : 1 ≤ I.p) :
    optValCP2 I = optRadius I := by
  obtain ⟨m, hm_val, hm_dist⟩ := exists_optValCP2_eq_cast I hp
  rw [hm_val, ← hrank.sortedDist_eq_cast m, hm_dist]

/-- Rank transformation of an instance `I`, replacing every distance $d_{ij} = D^m$ by its
rank $m \in \{0, \dots, K\}$. -/
noncomputable def rankInstance (I : PCenterInstance ι κ) [Nonempty ι] [Nonempty κ] :
    PCenterInstance ι κ where
  dist i j := ((Classical.choose (exists_sortedDist_eq I i j)).val : ℝ)
  p := I.p

@[simp]
lemma rankInstance_p (I : PCenterInstance ι κ) [Nonempty ι] [Nonempty κ] :
    (rankInstance I).p = I.p :=
  rfl

/-- Every feasible LP solution $(\tilde y, \tilde z)$ of $\overline{CP_1}$ projects to a feasible
LP solution $(\tilde y, \sum_{k=1}^K \tilde z^k)$ of $\overline{CP_2}$. -/
theorem feasibleCP2LP_of_feasibleCP1LP (I : PCenterInstance ι κ) [Nonempty ι] [Nonempty κ]
    {sol : P2Point κ (numDistinctSteps I)} (hsol : IsFeasibleCP1LP I sol) :
    IsFeasibleCP2LP I { y := sol.y, r := ∑ k : Fin (numDistinctSteps I), sol.z k } := by
  rcases hsol with ⟨hy_bnd, hz_bnd, hsum1, hsump, hord, hact⟩
  refine ⟨hy_bnd, ⟨?_, ?_⟩, hsum1, hsump, fun i k hk ↦ ?_⟩
  · dsimp only
    exact Finset.sum_nonneg fun k _ ↦ (hz_bnd k).1
  · dsimp only
    calc
      ∑ k : Fin (numDistinctSteps I), sol.z k ≤
          ∑ _ : Fin (numDistinctSteps I), (1 : ℝ) :=
        Finset.sum_le_sum fun k _ ↦ (hz_bnd k).2
      _ = (numDistinctSteps I : ℝ) := by simp
  · have hk_pos : (0 : ℝ) ≤ ((k.val + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
    have hmul_cov : ((k.val + 1 : ℕ) : ℝ) * 1 ≤
        ((k.val + 1 : ℕ) : ℝ) * (sol.z k + ∑ j ∈ nearFacilities I i k, sol.y j) :=
      mul_le_mul_of_nonneg_left (hact i k hk) hk_pos
    have hkz_le_r : ((k.val + 1 : ℕ) : ℝ) * sol.z k ≤
        ∑ q : Fin (numDistinctSteps I), sol.z q := by
      let prefixSet : Finset (Fin (numDistinctSteps I)) :=
        Finset.univ.filter (fun q : Fin (numDistinctSteps I) ↦ q.val ≤ k.val)
      have hcard_pref : prefixSet.card = k.val + 1 := card_fin_filter_le k
      calc
        ((k.val + 1 : ℕ) : ℝ) * sol.z k
            = (prefixSet.card : ℝ) * sol.z k := by rw [hcard_pref]
        _ = ∑ _ ∈ prefixSet, sol.z k := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ q ∈ prefixSet, sol.z q := by
            refine Finset.sum_le_sum fun q hq ↦ ?_
            have hqle : q ≤ k := Fin.le_def.mpr (Finset.mem_filter.mp hq).2
            exact hord.antitone hqle
        _ ≤ ∑ q : Fin (numDistinctSteps I), sol.z q :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
              fun q _ _ ↦ (hz_bnd q).1
    linarith

/-- Under Assumption 1 (`IsRankDistances`), the linear programming relaxation of $(CP_1)$ is at
least as tight as that of $(CP_2)$: $v(\overline{CP_1}) \ge v(\overline{CP_2})$. -/
theorem optValCP2LP_le_optValCP1LP (I : PCenterInstance ι κ) [Nonempty ι] [Nonempty κ]
    (hrank : IsRankDistances I) (hp : 1 ≤ I.p) :
    optValCP2LP I ≤ optValCP1LP I := by
  obtain ⟨S₀, hS₀, hcard₀, _⟩ := exists_opt_facilitySet I hp
  obtain ⟨solP2, hfeasP2, _⟩ := exists_feasibleP2Prime_of_facilitySet I hS₀ hcard₀
  have hfeasCP1 : IsFeasibleCP1LP I solP2 :=
    ((isFeasibleCP1_iff_isFeasibleP2Prime I solP2).mpr hfeasP2).1
  have hbdd2 : BddBelow {v | ∃ sol, IsFeasibleCP2LP I sol ∧ sol.r = v} := by
    refine ⟨0, ?_⟩
    rintro _ ⟨sol, hlp, rfl⟩
    exact hlp.2.1.1
  rw [optValCP2LP_def, optValCP1LP_def]
  refine le_csInf ⟨objP2 I solP2, ⟨solP2, hfeasCP1, rfl⟩⟩ ?_
  rintro _ ⟨sol, hcp1, rfl⟩
  let sol' : CP2Point κ := { y := sol.y, r := ∑ k : Fin (numDistinctSteps I), sol.z k }
  have hcp2 : IsFeasibleCP2LP I sol' := feasibleCP2LP_of_feasibleCP1LP I hcp1
  have hobj_eq : objP2 I sol = sol'.r := hrank.objP2_eq_sum sol
  rw [hobj_eq]
  exact csInf_le hbdd2 ⟨sol', hcp2, rfl⟩

/-! ### Joint Intended-Domain Non-Vacuity Witness -/

/-- Non-degenerate 3-client, 3-facility, $2$-center instance with unit-step distinct distances
$0 < 1 < 2$, witnessing joint satisfiability of `IsRankDistances`, `1 ≤ I.p`, `IsFeasibleCP1`,
and `IsFeasibleCP2`. -/
noncomputable def sampleRankInstance : PCenterInstance (Fin 3) (Fin 3) where
  dist i j :=
    if i = j then 0
    else if (i.val + 1) % 3 = j.val then 1
    else 2
  p := 2

lemma sampleRankInstance_nonvacuous :
    1 ≤ sampleRankInstance.p ∧
    (∃ sol : P2Point (Fin 3) (numDistinctSteps sampleRankInstance),
      IsFeasibleCP1 sampleRankInstance sol) ∧
    (∃ sol : CP2Point (Fin 3), IsFeasibleCP2 sampleRankInstance sol) := by
  have hp : 1 ≤ sampleRankInstance.p := by decide
  obtain ⟨S₀, hS₀, hcard₀, _⟩ := exists_opt_facilitySet sampleRankInstance hp
  obtain ⟨solP2, hfeasP2, _⟩ := exists_feasibleP2Prime_of_facilitySet sampleRankInstance hS₀ hcard₀
  have hcp1 : IsFeasibleCP1 sampleRankInstance solP2 :=
    (isFeasibleCP1_iff_isFeasibleP2Prime sampleRankInstance solP2).mpr hfeasP2
  obtain ⟨solCP2, _, hcp2, _, _, _⟩ := exists_feasibleCP2_of_feasibleCP1 sampleRankInstance hcp1
  exact ⟨hp, ⟨solP2, hcp1⟩, ⟨solCP2, hcp2⟩⟩

end FormulationCP2

end

end Papers.arxiv_2302_04591
