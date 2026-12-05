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

public import Papers.arxiv_2302_04591.Defs

/-!
# Compact Formulation $(CP_1)$ and Linear Relaxation Equivalence

Formalizes the $z$-ordering constraints, the augmented formulation $(P_2')$, client-wise
distance neighborhoods $N_i^k$, jump index sets $S_i$, active index sets $S_i \cup \{K\}$, and
the compact MILP formulation $(CP_1)$ together with its LP relaxation equivalence to $(P_2)$.

## Main declarations

* `IsZOrdered`: monotonicity condition $z^{k+1} \le z^k$ on step variables.
* `IsFeasibleP2PrimeLP`, `IsFeasibleP2Prime`, `optValP2Prime`, `optValP2PrimeLP`: formulation
  $(P_2')$ and its linear relaxation.
* `nearFacilities`, `jumpIndices`, `activeIndices`: client distance neighborhoods $N_i^k$,
  jump indices $S_i$, and active indices $S_i \cup \{K\}$.
* `card_jumpIndices_le_min`, `card_activeIndices_sum_le`: cardinality bounds on $S_i$ and
  $\sum_i |S_i \cup \{K\}|$.
* `optValP2PrimeLP_eq_optValP2LP`, `isZOrdered_of_isOptimalP2LP`: LP relaxation equivalence
  $v(\overline{P_2'}) = v(\overline{P_2})$ and $z$-ordering of optimal LP solutions.
* `IsFeasibleCP1LP`, `IsFeasibleCP1`, `optValCP1`, `optValCP1LP`: compact formulation $(CP_1)$.
* `isFeasibleCP1LP_iff_isFeasibleP2PrimeLP`, `isFeasibleCP1_iff_isFeasibleP2Prime`: equivalence
  of $(CP_1)$ and $(P_2')$ by backward dominance.
* `optValCP1_eq_optRadius`, `optValCP1LP_eq_optValP2LP`: validity of $(CP_1)$ as an MILP
  formulation and LP relaxation equivalence $v(\overline{CP_1}) = v(\overline{P_2})$.
-/

namespace Papers.arxiv_2302_04591

@[expose] public section

/-! ### Ordering Constraints and Formulation $(P_2')$ -/

/-- Step-variable ordering condition $z^{k+1} \le z^k$ for all adjacent indices. -/
def IsZOrdered {K : ℕ} (z : Fin K → ℝ) : Prop :=
  ∀ (k : Fin K) (hk : k.val + 1 < K), z ⟨k.val + 1, hk⟩ ≤ z k

lemma isZOrdered_iff {K : ℕ} (z : Fin K → ℝ) :
    IsZOrdered z ↔ ∀ (k : Fin K) (hk : k.val + 1 < K), z ⟨k.val + 1, hk⟩ ≤ z k :=
  Iff.rfl

lemma IsZOrdered.antitone {K : ℕ} {z : Fin K → ℝ} (hz : IsZOrdered z) : Antitone z := by
  intro a b hab
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hab
  induction d generalizing b with
  | zero =>
    have hEq : b = a := Fin.ext (by omega)
    subst hEq
    exact le_rfl
  | succ d ih =>
    let m : Fin K := ⟨a.val + d, by omega⟩
    have hm : m.val + 1 < K := by dsimp [m]; omega
    have hmb : (⟨m.val + 1, hm⟩ : Fin K) = b := Fin.ext (by dsimp [m]; omega)
    have hstep : z b ≤ z m := hmb ▸ hz m hm
    have hma : a ≤ m := Fin.le_def.mpr (by dsimp [m]; omega)
    have hmd : m.val = a.val + d := rfl
    exact hstep.trans (@ih m hma hmd)

lemma Antitone.isZOrdered {K : ℕ} {z : Fin K → ℝ} (hz : Antitone z) : IsZOrdered z :=
  fun k _ ↦ hz (Nat.le_succ k.val)

lemma isZOrdered_iff_antitone {K : ℕ} (z : Fin K → ℝ) :
    IsZOrdered z ↔ Antitone z :=
  ⟨IsZOrdered.antitone, Antitone.isZOrdered⟩

section Formulations

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- LP relaxation feasibility for $(P_2')$, adding $z$-ordering constraints to $\overline{P_2}$. -/
noncomputable def IsFeasibleP2PrimeLP (I : PCenterInstance ι κ) [Nonempty ι] [Nonempty κ]
    (sol : P2Point κ (numDistinctSteps I)) : Prop :=
  IsFeasibleP2LP I sol ∧ IsZOrdered sol.z

/-- Integer feasibility for $(P_2')$, adding $z$-ordering constraints to $(P_2)$. -/
noncomputable def IsFeasibleP2Prime (I : PCenterInstance ι κ) [Nonempty ι] [Nonempty κ]
    (sol : P2Point κ (numDistinctSteps I)) : Prop :=
  IsFeasibleP2 I sol ∧ IsZOrdered sol.z

/-- Optimal MILP value $v(P_2')$. -/
noncomputable def optValP2Prime (I : PCenterInstance ι κ) [Nonempty ι] [Nonempty κ] : ℝ :=
  sInf {r | ∃ sol, IsFeasibleP2Prime I sol ∧ objP2 I sol = r}

/-- Optimal LP relaxation value $v(\overline{P_2'})$. -/
noncomputable def optValP2PrimeLP (I : PCenterInstance ι κ) [Nonempty ι] [Nonempty κ] : ℝ :=
  sInf {r | ∃ sol, IsFeasibleP2PrimeLP I sol ∧ objP2 I sol = r}

lemma isFeasibleP2PrimeLP_iff (I : PCenterInstance ι κ) [Nonempty ι] [Nonempty κ]
    (sol : P2Point κ (numDistinctSteps I)) :
    IsFeasibleP2PrimeLP I sol ↔ IsFeasibleP2LP I sol ∧ IsZOrdered sol.z :=
  Iff.rfl

lemma isFeasibleP2Prime_iff (I : PCenterInstance ι κ) [Nonempty ι] [Nonempty κ]
    (sol : P2Point κ (numDistinctSteps I)) :
    IsFeasibleP2Prime I sol ↔ IsFeasibleP2 I sol ∧ IsZOrdered sol.z :=
  Iff.rfl

lemma optValP2Prime_def (I : PCenterInstance ι κ) [Nonempty ι] [Nonempty κ] :
    optValP2Prime I = sInf {r | ∃ sol, IsFeasibleP2Prime I sol ∧ objP2 I sol = r} :=
  rfl

lemma optValP2PrimeLP_def (I : PCenterInstance ι κ) [Nonempty ι] [Nonempty κ] :
    optValP2PrimeLP I = sInf {r | ∃ sol, IsFeasibleP2PrimeLP I sol ∧ objP2 I sol = r} :=
  rfl

/-! ### Client Distance Neighborhoods, Jump Indices, and Active Indices -/

/-- Set $N_i^k = \{j \in \mathcal{M} \mid d_{ij} < D^k\}$ of facilities strictly within distance
$D^k$ from client $i$, where `k : Fin K` indexes $k + 1 \in \{1, \dots, K\}$. -/
noncomputable def nearFacilities (I : PCenterInstance ι κ) [Nonempty ι] [Nonempty κ]
    (i : ι) (k : Fin (numDistinctSteps I)) : Finset κ := by
  classical
  exact Finset.univ.filter (fun j ↦ I.dist i j < sortedDist I k.succ)

@[simp]
lemma mem_nearFacilities_iff (I : PCenterInstance ι κ) [Nonempty ι] [Nonempty κ]
    (i : ι) (k : Fin (numDistinctSteps I)) (j : κ) :
    j ∈ nearFacilities I i k ↔ I.dist i j < sortedDist I k.succ := by
  classical
  simp [nearFacilities]

lemma nearFacilities_def (I : PCenterInstance ι κ) [Nonempty ι] [Nonempty κ]
    (i : ι) (k : Fin (numDistinctSteps I)) :
    nearFacilities I i k =
      @Finset.filter κ (fun j ↦ I.dist i j < sortedDist I k.succ)
        (Classical.decPred _) Finset.univ :=
  rfl

/-- Neighborhood monotonicity: $N_i^{k_1} \subseteq N_i^{k_2}$ whenever $k_1 \le k_2$. -/
lemma nearFacilities_mono (I : PCenterInstance ι κ) [Nonempty ι] [Nonempty κ]
    (i : ι) {k₁ k₂ : Fin (numDistinctSteps I)} (hk : k₁ ≤ k₂) :
    nearFacilities I i k₁ ⊆ nearFacilities I i k₂ := by
  intro j hj
  rw [mem_nearFacilities_iff] at hj ⊢
  exact hj.trans_le ((sortedDist I).monotone (Nat.succ_le_succ hk))

/-- Two consecutive neighborhoods $N_i^k$ and $N_i^{k+1}$ coincide if and only if no facility
lies at exact distance $D^k$ from client $i$. -/
lemma nearFacilities_eq_succ_iff (I : PCenterInstance ι κ) [Nonempty ι] [Nonempty κ]
    (i : ι) (k : Fin (numDistinctSteps I)) (hk : k.val + 1 < numDistinctSteps I) :
    nearFacilities I i k = nearFacilities I i ⟨k.val + 1, hk⟩ ↔
      ¬ ∃ j : κ, I.dist i j = sortedDist I k.succ := by
  constructor
  · rintro heq ⟨j, hj⟩
    have hlt_idx : k.succ < (⟨k.val + 1, hk⟩ : Fin (numDistinctSteps I)).succ := by
      simp [Fin.lt_def]
    have hlt_dist :
        sortedDist I k.succ <
          sortedDist I (⟨k.val + 1, hk⟩ : Fin (numDistinctSteps I)).succ :=
      sortedDist_strictMono I hlt_idx
    have hj_succ : j ∈ nearFacilities I i ⟨k.val + 1, hk⟩ := by
      rw [mem_nearFacilities_iff, hj]
      exact hlt_dist
    rw [← heq, mem_nearFacilities_iff, hj] at hj_succ
    exact lt_irrefl _ hj_succ
  · intro hno
    ext j
    simp only [mem_nearFacilities_iff]
    constructor
    · intro hj
      exact hj.trans_le ((sortedDist I).monotone (Nat.succ_le_succ (Nat.le_succ k.val)))
    · intro hj
      obtain ⟨q, hq⟩ := exists_sortedDist_eq I i j
      rw [← hq] at hj
      have hq_lt : q < (⟨k.val + 1, hk⟩ : Fin (numDistinctSteps I)).succ :=
        (sortedDist_strictMono I).lt_iff_lt.mp hj
      have hq_ne : q ≠ k.succ := by
        intro hqeq
        apply hno
        refine ⟨j, ?_⟩
        rw [← hq, hqeq]
      have hq_lt' : q < k.succ := by
        rw [Fin.lt_def] at hq_lt ⊢
        simp only [Fin.val_succ] at hq_lt ⊢
        have hne_val : q.val ≠ k.val + 1 := by
          intro hval
          exact hq_ne (Fin.ext hval)
        omega
      rw [← hq]
      exact sortedDist_strictMono I hq_lt'

/-- Jump index set $S_i = \{k \in \{1, \dots, K-1\} \mid N_i^k \neq N_i^{k+1}\}$ for client $i$. -/
noncomputable def jumpIndices (I : PCenterInstance ι κ) [Nonempty ι] [Nonempty κ]
    (i : ι) : Finset (Fin (numDistinctSteps I)) := by
  classical
  exact Finset.univ.filter fun k ↦
    ∃ hk : k.val + 1 < numDistinctSteps I,
      nearFacilities I i k ≠ nearFacilities I i ⟨k.val + 1, hk⟩

lemma mem_jumpIndices_iff (I : PCenterInstance ι κ) [Nonempty ι] [Nonempty κ]
    (i : ι) (k : Fin (numDistinctSteps I)) :
    k ∈ jumpIndices I i ↔
      ∃ hk : k.val + 1 < numDistinctSteps I,
        nearFacilities I i k ≠ nearFacilities I i ⟨k.val + 1, hk⟩ := by
  classical
  simp [jumpIndices]

/-- Each client $i$ has at most $\min(|\mathcal{M}|, K)$ jump indices in $S_i$. -/
theorem card_jumpIndices_le_min (I : PCenterInstance ι κ) [Nonempty ι] [Nonempty κ]
    (i : ι) :
    (jumpIndices I i).card ≤ min (Fintype.card κ) (numDistinctSteps I) := by
  refine le_min ?_ ?_
  · have hex : ∀ k : jumpIndices I i, ∃ j : κ, I.dist i j = sortedDist I k.1.succ := by
      rintro ⟨k, hk⟩
      obtain ⟨hkl, hne⟩ := (mem_jumpIndices_iff I i k).mp hk
      by_contra hno
      exact hne ((nearFacilities_eq_succ_iff I i k hkl).mpr hno)
    choose f hf using hex
    have hinj : Function.Injective f := by
      intro k₁ k₂ hfeq
      have hdist : sortedDist I k₁.1.succ = sortedDist I k₂.1.succ := by
        rw [← hf k₁, ← hf k₂, hfeq]
      have hsucc : k₁.1.succ = k₂.1.succ := (sortedDist_strictMono I).injective hdist
      exact Subtype.ext (Fin.succ_inj.mp hsucc)
    simpa using Fintype.card_le_of_injective f hinj
  · simpa using Finset.card_le_univ (jumpIndices I i)

/-- Active covering constraint indices $S_i \cup \{K\}$ for client $i$. -/
noncomputable def activeIndices (I : PCenterInstance ι κ) [Nonempty ι] [Nonempty κ]
    (i : ι) : Finset (Fin (numDistinctSteps I)) := by
  classical
  exact Finset.univ.filter fun k ↦
    k.val + 1 = numDistinctSteps I ∨
      ∃ hk : k.val + 1 < numDistinctSteps I,
        nearFacilities I i k ≠ nearFacilities I i ⟨k.val + 1, hk⟩

lemma mem_activeIndices_iff (I : PCenterInstance ι κ) [Nonempty ι] [Nonempty κ]
    (i : ι) (k : Fin (numDistinctSteps I)) :
    k ∈ activeIndices I i ↔ k.val + 1 = numDistinctSteps I ∨ k ∈ jumpIndices I i := by
  classical
  simp [activeIndices, jumpIndices]

lemma activeIndices_eq_insert (I : PCenterInstance ι κ) [Nonempty ι] [Nonempty κ]
    (hK : 0 < numDistinctSteps I) (i : ι) :
    activeIndices I i =
      insert ⟨numDistinctSteps I - 1, Nat.sub_lt hK Nat.zero_lt_one⟩ (jumpIndices I i) := by
  ext k
  simp only [mem_activeIndices_iff, Finset.mem_insert, Fin.ext_iff]
  have hk_lt : k.val < numDistinctSteps I := k.isLt
  have hK1 : numDistinctSteps I - 1 + 1 = numDistinctSteps I := Nat.sub_add_cancel hK
  constructor
  · rintro (h | h)
    · left; omega
    · exact Or.inr h
  · rintro (h | h)
    · left; omega
    · exact Or.inr h

/-- The total number of active covering constraints $\sum_{i \in \mathcal{N}} |S_i \cup \{K\}|$
is bounded by $|\mathcal{N}| \min(|\mathcal{M}| + 1, K)$ whenever $K > 0$. -/
theorem card_activeIndices_sum_le (I : PCenterInstance ι κ) [Nonempty ι] [Nonempty κ]
    (hK : 0 < numDistinctSteps I) :
    ∑ i : ι, (activeIndices I i).card ≤
      Fintype.card ι * min (Fintype.card κ + 1) (numDistinctSteps I) := by
  calc
    ∑ i : ι, (activeIndices I i).card
        ≤ ∑ _ : ι, min (Fintype.card κ + 1) (numDistinctSteps I) := by
          refine Finset.sum_le_sum fun i _ ↦ le_min ?_ ?_
          · rw [activeIndices_eq_insert I hK i]
            exact (Finset.card_insert_le _ _).trans
              (Nat.add_le_add_right
                ((card_jumpIndices_le_min I i).trans (min_le_left _ _)) 1)
          · simpa using Finset.card_le_univ (activeIndices I i)
    _ = Fintype.card ι * min (Fintype.card κ + 1) (numDistinctSteps I) := by simp

/-! ### Monotone Envelope and LP Relaxation Equivalence $v(\overline{P_2'}) = v(\overline{P_2})$ -/

/-- Minimal $z$-vector induced by facility opening vector $y$:
$\hat{z}^k = \max\bigl(0, \max_{i \in \mathcal{N}} (1 - \sum_{j \in N_i^k} y_j)\bigr)$. -/
noncomputable def zEnvelope (I : PCenterInstance ι κ) [Nonempty ι] [Nonempty κ]
    (y : κ → ℝ) (k : Fin (numDistinctSteps I)) : ℝ :=
  max 0 (Finset.univ.sup' Finset.univ_nonempty fun i ↦
    1 - ∑ j ∈ nearFacilities I i k, y j)

lemma zEnvelope_def (I : PCenterInstance ι κ) [Nonempty ι] [Nonempty κ]
    (y : κ → ℝ) (k : Fin (numDistinctSteps I)) :
    zEnvelope I y k =
      max 0 (Finset.univ.sup' Finset.univ_nonempty fun i ↦
        1 - ∑ j ∈ nearFacilities I i k, y j) :=
  rfl

lemma zEnvelope_nonneg (I : PCenterInstance ι κ) [Nonempty ι] [Nonempty κ]
    (y : κ → ℝ) (k : Fin (numDistinctSteps I)) :
    0 ≤ zEnvelope I y k :=
  le_max_left _ _

lemma zEnvelope_le_one (I : PCenterInstance ι κ) [Nonempty ι] [Nonempty κ]
    {y : κ → ℝ} (hy : ∀ j, 0 ≤ y j) (k : Fin (numDistinctSteps I)) :
    zEnvelope I y k ≤ 1 := by
  rw [zEnvelope_def]
  refine max_le zero_le_one (Finset.sup'_le _ _ fun i _ ↦ ?_)
  have hsum : 0 ≤ ∑ j ∈ nearFacilities I i k, y j := Finset.sum_nonneg fun j _ ↦ hy j
  linarith

lemma isZOrdered_zEnvelope (I : PCenterInstance ι κ) [Nonempty ι] [Nonempty κ]
    {y : κ → ℝ} (hy : ∀ j, 0 ≤ y j) :
    IsZOrdered (zEnvelope I y) := by
  intro k hk
  rw [zEnvelope_def, zEnvelope_def]
  refine max_le (le_max_left _ _) ?_
  refine (Finset.sup'_le _ _ fun i _ ↦ ?_).trans (le_max_right _ _)
  have hsub : nearFacilities I i k ⊆ nearFacilities I i ⟨k.val + 1, hk⟩ :=
    nearFacilities_mono I i (Nat.le_succ k.val)
  have hsum :
      ∑ j ∈ nearFacilities I i k, y j ≤
        ∑ j ∈ nearFacilities I i ⟨k.val + 1, hk⟩, y j :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub fun j _ _ ↦ hy j
  have hle :
      1 - ∑ j ∈ nearFacilities I i ⟨k.val + 1, hk⟩, y j ≤
        1 - ∑ j ∈ nearFacilities I i k, y j := by
    linarith
  exact hle.trans (Finset.le_sup'
    (fun i' ↦ 1 - ∑ j ∈ nearFacilities I i' k, y j) (Finset.mem_univ i))

lemma one_le_zEnvelope_add_sum (I : PCenterInstance ι κ) [Nonempty ι] [Nonempty κ]
    (y : κ → ℝ) (i : ι) (k : Fin (numDistinctSteps I)) :
    1 ≤ zEnvelope I y k + ∑ j ∈ nearFacilities I i k, y j := by
  have hle :
      1 - ∑ j ∈ nearFacilities I i k, y j ≤ zEnvelope I y k :=
    (Finset.le_sup' (fun i' ↦ 1 - ∑ j ∈ nearFacilities I i' k, y j) (Finset.mem_univ i)).trans
      (le_max_right _ _)
  linarith

lemma zEnvelope_le_of_isFeasibleP2LP (I : PCenterInstance ι κ) [Nonempty ι] [Nonempty κ]
    {sol : P2Point κ (numDistinctSteps I)} (hsol : IsFeasibleP2LP I sol)
    (k : Fin (numDistinctSteps I)) :
    zEnvelope I sol.y k ≤ sol.z k := by
  rw [isFeasibleP2LP_iff] at hsol
  rw [zEnvelope_def]
  refine max_le (hsol.2.1 k).1 (Finset.sup'_le _ _ fun i _ ↦ ?_)
  have hcov := hsol.2.2.2.2 i k
  have hnf :
      Finset.univ.filter (fun j ↦ I.dist i j < sortedDist I k.succ) =
        nearFacilities I i k := by
    ext j
    simp
  rw [hnf] at hcov
  linarith

lemma isFeasibleP2PrimeLP_zEnvelope (I : PCenterInstance ι κ) [Nonempty ι] [Nonempty κ]
    {sol : P2Point κ (numDistinctSteps I)} (hsol : IsFeasibleP2LP I sol) :
    IsFeasibleP2PrimeLP I { y := sol.y, z := zEnvelope I sol.y } := by
  have hlp := (isFeasibleP2LP_iff I sol).mp hsol
  rw [isFeasibleP2PrimeLP_iff, isFeasibleP2LP_iff]
  refine ⟨⟨hlp.1, fun k ↦ ⟨zEnvelope_nonneg I sol.y k,
      zEnvelope_le_one I (fun j ↦ (hlp.1 j).1) k⟩,
    hlp.2.2.1, hlp.2.2.2.1, fun i k ↦ ?_⟩, isZOrdered_zEnvelope I (fun j ↦ (hlp.1 j).1)⟩
  have hnf :
      Finset.univ.filter (fun j ↦ I.dist i j < sortedDist I k.succ) =
        nearFacilities I i k := by
    ext j
    simp
  rw [hnf]
  exact one_le_zEnvelope_add_sum I sol.y i k

lemma objP2_zEnvelope_le (I : PCenterInstance ι κ) [Nonempty ι] [Nonempty κ]
    {sol : P2Point κ (numDistinctSteps I)} (hsol : IsFeasibleP2LP I sol) :
    objP2 I { y := sol.y, z := zEnvelope I sol.y } ≤ objP2 I sol := by
  rw [objP2_def, objP2_def]
  gcongr with k _
  · have hlt : sortedDist I k.castSucc < sortedDist I k.succ :=
      sortedDist_strictMono I Fin.castSucc_lt_succ
    linarith
  · exact zEnvelope_le_of_isFeasibleP2LP I hsol k

lemma exists_feasibleP2Prime_of_facilitySet (I : PCenterInstance ι κ) [Nonempty ι] [Nonempty κ]
    {S : Finset κ} (hS : S.Nonempty) (hcard : S.card ≤ I.p) :
    ∃ sol : P2Point κ (numDistinctSteps I),
      IsFeasibleP2Prime I sol ∧ objP2 I sol = radius I S hS := by
  classical
  let R := radius I S hS
  let sol : P2Point κ (numDistinctSteps I) :=
    { y := fun j ↦ if j ∈ S then 1 else 0
      z := fun k ↦ if sortedDist I k.succ ≤ R then 1 else 0 }
  refine ⟨sol, ⟨⟨?_, fun j ↦ by dsimp [sol]; split_ifs <;> simp,
    fun k ↦ by dsimp [sol]; split_ifs <;> simp⟩, ?_⟩, ?_⟩
  · rw [isFeasibleP2LP_iff]
    refine ⟨fun j ↦ by dsimp [sol]; split_ifs <;> norm_num,
      fun k ↦ by dsimp [sol]; split_ifs <;> norm_num, ?_, ?_, fun i k ↦ ?_⟩
    · simp only [sol, Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter]
      exact_mod_cast Finset.one_le_card.mpr hS
    · simp only [sol, Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter]
      exact_mod_cast hcard
    · by_cases hk : sortedDist I k.succ ≤ R
      · have hz : sol.z k = 1 := by simp [sol, hk]
        have hnonneg :
            0 ≤ ∑ j ∈ Finset.univ.filter (fun j ↦ I.dist i j < sortedDist I k.succ),
              sol.y j :=
          Finset.sum_nonneg fun j _ ↦ by dsimp [sol]; split_ifs <;> norm_num
        linarith
      · push Not at hk
        obtain ⟨j, hjS, hmin⟩ := Finset.exists_mem_eq_inf' hS (I.dist i)
        have hdist_lt : I.dist i j < sortedDist I k.succ := by
          calc
            I.dist i j = clientDist I S hS i := hmin.symm
            _ ≤ R := Finset.le_sup' (clientDist I S hS) (Finset.mem_univ i)
            _ < sortedDist I k.succ := hk
        have hjmem : j ∈ Finset.univ.filter (fun j' ↦ I.dist i j' < sortedDist I k.succ) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ j, hdist_lt⟩
        have hyj : sol.y j = 1 := by simp [sol, hjS]
        have hle_sum :
            1 ≤ ∑ j' ∈ Finset.univ.filter (fun j' ↦ I.dist i j' < sortedDist I k.succ),
              sol.y j' := by
          rw [← hyj]
          refine Finset.single_le_sum (fun j' _ ↦ ?_) hjmem
          dsimp [sol]; split_ifs <;> norm_num
        have hz0 : sol.z k = 0 := by simp [sol, not_le.mpr hk]
        linarith
  · intro k hk
    dsimp [sol]
    split_ifs with h1 h2 h2
    · exact le_rfl
    · exfalso
      apply h2
      exact ((sortedDist I).monotone (Nat.succ_le_succ (Nat.le_succ k.val))).trans h1
    · exact zero_le_one
    · exact le_rfl
  · obtain ⟨i₀, _, hmax⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (clientDist I S hS)
    obtain ⟨j₀, _, hmin⟩ := Finset.exists_mem_eq_inf' hS (I.dist i₀)
    obtain ⟨m, hm⟩ := exists_sortedDist_eq I i₀ j₀
    have hRm : sortedDist I m = R := by
      rw [hm]
      dsimp [R]
      rw [radius_def, hmax, clientDist_def]
      exact hmin.symm
    rw [objP2_def]
    have hsum :
        (∑ k : Fin (numDistinctSteps I),
          (sortedDist I k.succ - sortedDist I k.castSucc) * sol.z k) =
        ∑ k ∈ Finset.univ.filter (fun k : Fin (numDistinctSteps I) ↦ k.val < m.val),
          (sortedDist I k.succ - sortedDist I k.castSucc) := by
      calc
        (∑ k : Fin (numDistinctSteps I),
          (sortedDist I k.succ - sortedDist I k.castSucc) * sol.z k)
            = ∑ k : Fin (numDistinctSteps I),
                if k.val < m.val then (sortedDist I k.succ - sortedDist I k.castSucc) else 0 := by
              refine Finset.sum_congr rfl fun k _ ↦ ?_
              dsimp [sol]
              split_ifs with h1 h2 h2
              · ring
              · exfalso
                rw [← hRm] at h1
                have hle : k.succ ≤ m := (sortedDist I).le_iff_le.mp h1
                exact h2 (Nat.lt_of_succ_le hle)
              · exfalso
                apply h1
                rw [← hRm]
                exact (sortedDist I).monotone (Nat.succ_le_of_lt h2)
              · ring
        _ = ∑ k ∈ Finset.univ.filter (fun k : Fin (numDistinctSteps I) ↦ k.val < m.val),
              (sortedDist I k.succ - sortedDist I k.castSucc) := by
              rw [Finset.sum_filter]
    rw [hsum, telescope_sortedDist I m, hRm]

/-- Adding the $z$-ordering constraints $z^k \ge z^{k+1}$ to $(P_2)$ does not change the
optimal value of the linear programming relaxation: $v(\overline{P_2'}) = v(\overline{P_2})$. -/
theorem optValP2PrimeLP_eq_optValP2LP (I : PCenterInstance ι κ) [Nonempty ι] [Nonempty κ]
    (hp : 1 ≤ I.p) :
    optValP2PrimeLP I = optValP2LP I := by
  obtain ⟨S₀, hS₀, hcard₀, _⟩ := exists_opt_facilitySet I hp
  obtain ⟨sol₀, hfeas₀, _⟩ := exists_feasibleP2Prime_of_facilitySet I hS₀ hcard₀
  have hnePrime : {r | ∃ sol, IsFeasibleP2PrimeLP I sol ∧ objP2 I sol = r}.Nonempty :=
    ⟨objP2 I sol₀, ⟨sol₀, ⟨hfeas₀.1.1, hfeas₀.2⟩, rfl⟩⟩
  have hneP2 : {r | ∃ sol, IsFeasibleP2LP I sol ∧ objP2 I sol = r}.Nonempty :=
    ⟨objP2 I sol₀, ⟨sol₀, hfeas₀.1.1, rfl⟩⟩
  have hbddP2 : BddBelow {r | ∃ sol, IsFeasibleP2LP I sol ∧ objP2 I sol = r} := by
    refine ⟨sortedDist I 0, ?_⟩
    rintro _ ⟨sol, hlp, rfl⟩
    exact objP2_ge_sortedDist_zero I hlp
  have hbddPrime : BddBelow {r | ∃ s, IsFeasibleP2PrimeLP I s ∧ objP2 I s = r} := by
    refine ⟨sortedDist I 0, ?_⟩
    rintro _ ⟨s, hs, rfl⟩
    exact objP2_ge_sortedDist_zero I hs.1
  apply le_antisymm
  · rw [optValP2PrimeLP_def, optValP2LP_def]
    refine le_csInf hneP2 ?_
    rintro _ ⟨sol, hlp, rfl⟩
    let solHat : P2Point κ (numDistinctSteps I) := { y := sol.y, z := zEnvelope I sol.y }
    have hprime : IsFeasibleP2PrimeLP I solHat := isFeasibleP2PrimeLP_zEnvelope I hlp
    exact (csInf_le hbddPrime ⟨solHat, hprime, rfl⟩).trans (objP2_zEnvelope_le I hlp)
  · rw [optValP2LP_def, optValP2PrimeLP_def]
    exact csInf_le_csInf hbddP2 hnePrime fun _ ⟨sol, hprime, hr⟩ ↦ ⟨sol, hprime.1, hr⟩

/-- Every optimal LP solution of $\overline{P_2}$ automatically satisfies the step-ordering
constraints $z^{k+1} \le z^k$. -/
theorem isZOrdered_of_isOptimalP2LP (I : PCenterInstance ι κ) [Nonempty ι] [Nonempty κ]
    {sol : P2Point κ (numDistinctSteps I)} (hsol : IsFeasibleP2LP I sol)
    (hopt : objP2 I sol = optValP2LP I) :
    IsZOrdered sol.z := by
  let solHat : P2Point κ (numDistinctSteps I) := { y := sol.y, z := zEnvelope I sol.y }
  have hprime : IsFeasibleP2PrimeLP I solHat := isFeasibleP2PrimeLP_zEnvelope I hsol
  have hbddP2 : BddBelow {r | ∃ s, IsFeasibleP2LP I s ∧ objP2 I s = r} := by
    refine ⟨sortedDist I 0, ?_⟩
    rintro _ ⟨s, hs, rfl⟩
    exact objP2_ge_sortedDist_zero I hs
  have hle_opt : optValP2LP I ≤ objP2 I solHat := by
    rw [optValP2LP_def]
    exact csInf_le hbddP2 ⟨solHat, hprime.1, rfl⟩
  have heq_obj : objP2 I solHat = objP2 I sol :=
    le_antisymm (objP2_zEnvelope_le I hsol) (hopt ▸ hle_opt)
  have hsum_zero :
      ∑ k : Fin (numDistinctSteps I),
        (sortedDist I k.succ - sortedDist I k.castSucc) * (sol.z k - zEnvelope I sol.y k) = 0 := by
    have hdiff : objP2 I sol - objP2 I solHat = 0 := by linarith
    rw [objP2_def, objP2_def] at hdiff
    have hsub :
        (∑ k : Fin (numDistinctSteps I),
          (sortedDist I k.succ - sortedDist I k.castSucc) * sol.z k) -
        (∑ k : Fin (numDistinctSteps I),
          (sortedDist I k.succ - sortedDist I k.castSucc) * zEnvelope I sol.y k) = 0 := by
      linarith
    rw [← Finset.sum_sub_distrib] at hsub
    simpa [mul_sub] using hsub
  have hnonneg :
      ∀ k ∈ (Finset.univ : Finset (Fin (numDistinctSteps I))),
        0 ≤ (sortedDist I k.succ - sortedDist I k.castSucc) *
          (sol.z k - zEnvelope I sol.y k) := by
    intro k _
    have hlt : sortedDist I k.castSucc < sortedDist I k.succ :=
      sortedDist_strictMono I Fin.castSucc_lt_succ
    have hzle := zEnvelope_le_of_isFeasibleP2LP I hsol k
    exact mul_nonneg (by linarith) (by linarith)
  have hterm_zero := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hsum_zero
  have hz_eq : sol.z = zEnvelope I sol.y := by
    funext k
    have hk0 := hterm_zero k (Finset.mem_univ k)
    have hlt : sortedDist I k.castSucc < sortedDist I k.succ :=
      sortedDist_strictMono I Fin.castSucc_lt_succ
    have hne : sortedDist I k.succ - sortedDist I k.castSucc ≠ 0 := by linarith
    rcases mul_eq_zero.mp hk0 with h1 | h2
    · exact absurd h1 hne
    · linarith
  rw [hz_eq]
  exact hprime.2

/-! ### Compact Formulation $(CP_1)$ -/

/-- LP relaxation feasibility for the compact formulation $(CP_1)$, retaining only covering
constraints at active indices $k \in S_i \cup \{K\}$. -/
noncomputable def IsFeasibleCP1LP (I : PCenterInstance ι κ) [Nonempty ι] [Nonempty κ]
    (sol : P2Point κ (numDistinctSteps I)) : Prop :=
  (∀ j, 0 ≤ sol.y j ∧ sol.y j ≤ 1) ∧
  (∀ k, 0 ≤ sol.z k ∧ sol.z k ≤ 1) ∧
  (1 ≤ ∑ j : κ, sol.y j) ∧
  (∑ j : κ, sol.y j ≤ (I.p : ℝ)) ∧
  IsZOrdered sol.z ∧
  (∀ (i : ι) (k : Fin (numDistinctSteps I)), k ∈ activeIndices I i →
    1 ≤ sol.z k + ∑ j ∈ nearFacilities I i k, sol.y j)

/-- Integer feasibility for $(CP_1)$: LP feasibility together with $y_j, z^k \in \{0, 1\}$. -/
noncomputable def IsFeasibleCP1 (I : PCenterInstance ι κ) [Nonempty ι] [Nonempty κ]
    (sol : P2Point κ (numDistinctSteps I)) : Prop :=
  IsFeasibleCP1LP I sol ∧
  (∀ j : κ, sol.y j ∈ ({0, 1} : Set ℝ)) ∧
  (∀ k : Fin (numDistinctSteps I), sol.z k ∈ ({0, 1} : Set ℝ))

/-- Optimal MILP value $v(CP_1)$. -/
noncomputable def optValCP1 (I : PCenterInstance ι κ) [Nonempty ι] [Nonempty κ] : ℝ :=
  sInf {r | ∃ sol, IsFeasibleCP1 I sol ∧ objP2 I sol = r}

/-- Optimal LP relaxation value $v(\overline{CP_1})$. -/
noncomputable def optValCP1LP (I : PCenterInstance ι κ) [Nonempty ι] [Nonempty κ] : ℝ :=
  sInf {r | ∃ sol, IsFeasibleCP1LP I sol ∧ objP2 I sol = r}

lemma isFeasibleCP1LP_iff (I : PCenterInstance ι κ) [Nonempty ι] [Nonempty κ]
    (sol : P2Point κ (numDistinctSteps I)) :
    IsFeasibleCP1LP I sol ↔
      (∀ j, 0 ≤ sol.y j ∧ sol.y j ≤ 1) ∧
      (∀ k, 0 ≤ sol.z k ∧ sol.z k ≤ 1) ∧
      (1 ≤ ∑ j : κ, sol.y j) ∧
      (∑ j : κ, sol.y j ≤ (I.p : ℝ)) ∧
      IsZOrdered sol.z ∧
      (∀ (i : ι) (k : Fin (numDistinctSteps I)), k ∈ activeIndices I i →
        1 ≤ sol.z k + ∑ j ∈ nearFacilities I i k, sol.y j) :=
  Iff.rfl

lemma isFeasibleCP1_iff (I : PCenterInstance ι κ) [Nonempty ι] [Nonempty κ]
    (sol : P2Point κ (numDistinctSteps I)) :
    IsFeasibleCP1 I sol ↔
      IsFeasibleCP1LP I sol ∧
      (∀ j : κ, sol.y j ∈ ({0, 1} : Set ℝ)) ∧
      (∀ k : Fin (numDistinctSteps I), sol.z k ∈ ({0, 1} : Set ℝ)) :=
  Iff.rfl

lemma optValCP1_def (I : PCenterInstance ι κ) [Nonempty ι] [Nonempty κ] :
    optValCP1 I = sInf {r | ∃ sol, IsFeasibleCP1 I sol ∧ objP2 I sol = r} :=
  rfl

lemma optValCP1LP_def (I : PCenterInstance ι κ) [Nonempty ι] [Nonempty κ] :
    optValCP1LP I = sInf {r | ∃ sol, IsFeasibleCP1LP I sol ∧ objP2 I sol = r} :=
  rfl

/-- By backward induction from $k = K$, every inactive covering constraint $k \notin S_i \cup \{K\}$
in $(P_2')$ is dominated by the covering constraint at $k + 1$ together with $z^k \ge z^{k+1}$. -/
theorem isFeasibleCP1LP_iff_isFeasibleP2PrimeLP (I : PCenterInstance ι κ)
    [Nonempty ι] [Nonempty κ] (sol : P2Point κ (numDistinctSteps I)) :
    IsFeasibleCP1LP I sol ↔ IsFeasibleP2PrimeLP I sol := by
  constructor
  · intro hcp
    rw [isFeasibleCP1LP_iff] at hcp
    rcases hcp with ⟨hy, hz, hsum1, hsump, hord, hact⟩
    rw [isFeasibleP2PrimeLP_iff, isFeasibleP2LP_iff]
    refine ⟨⟨hy, hz, hsum1, hsump, fun i k ↦ ?_⟩, hord⟩
    have hnf :
        Finset.univ.filter (fun j ↦ I.dist i j < sortedDist I k.succ) =
          nearFacilities I i k := by
      ext j
      simp
    rw [hnf]
    have hback :
        ∀ (d : ℕ) (m : Fin (numDistinctSteps I)),
          m.val + d + 1 = numDistinctSteps I →
          1 ≤ sol.z m + ∑ j ∈ nearFacilities I i m, sol.y j := by
      intro d
      induction d with
      | zero =>
        intro m hm
        have hm_act : m ∈ activeIndices I i :=
          (mem_activeIndices_iff I i m).mpr (Or.inl (by omega))
        exact hact i m hm_act
      | succ d ih =>
        intro m hm
        have hlt : m.val + 1 < numDistinctSteps I := by omega
        let m' : Fin (numDistinctSteps I) := ⟨m.val + 1, hlt⟩
        by_cases heq : nearFacilities I i m = nearFacilities I i m'
        · have hih := ih m' (by dsimp [m']; omega)
          have hzle : sol.z m' ≤ sol.z m := hord m hlt
          rw [heq]
          linarith
        · have hm_act : m ∈ activeIndices I i :=
            (mem_activeIndices_iff I i m).mpr
              (Or.inr ((mem_jumpIndices_iff I i m).mpr ⟨hlt, heq⟩))
          exact hact i m hm_act
    have hk_lt := k.isLt
    exact hback (numDistinctSteps I - 1 - k.val) k (by omega)
  · intro hp2
    rw [isFeasibleP2PrimeLP_iff, isFeasibleP2LP_iff] at hp2
    rcases hp2 with ⟨⟨hy, hz, hsum1, hsump, hcov⟩, hord⟩
    rw [isFeasibleCP1LP_iff]
    refine ⟨hy, hz, hsum1, hsump, hord, fun i k _ ↦ ?_⟩
    have hnf :
        nearFacilities I i k =
          Finset.univ.filter (fun j ↦ I.dist i j < sortedDist I k.succ) := by
      ext j
      simp
    rw [hnf]
    exact hcov i k

/-- Integer feasibility equivalence between $(CP_1)$ and $(P_2')$. -/
theorem isFeasibleCP1_iff_isFeasibleP2Prime (I : PCenterInstance ι κ)
    [Nonempty ι] [Nonempty κ] (sol : P2Point κ (numDistinctSteps I)) :
    IsFeasibleCP1 I sol ↔ IsFeasibleP2Prime I sol := by
  rw [isFeasibleCP1_iff, isFeasibleP2Prime_iff, isFeasibleP2_iff,
    isFeasibleCP1LP_iff_isFeasibleP2PrimeLP, isFeasibleP2PrimeLP_iff]
  tauto

theorem optValCP1LP_eq_optValP2PrimeLP (I : PCenterInstance ι κ) [Nonempty ι] [Nonempty κ] :
    optValCP1LP I = optValP2PrimeLP I := by
  rw [optValCP1LP_def, optValP2PrimeLP_def]
  congr 1
  ext r
  simp only [Set.mem_ofPred_eq, isFeasibleCP1LP_iff_isFeasibleP2PrimeLP]

theorem optValCP1_eq_optValP2Prime (I : PCenterInstance ι κ) [Nonempty ι] [Nonempty κ] :
    optValCP1 I = optValP2Prime I := by
  rw [optValCP1_def, optValP2Prime_def]
  congr 1
  ext r
  simp only [Set.mem_ofPred_eq, isFeasibleCP1_iff_isFeasibleP2Prime]

theorem optValP2Prime_eq_optValP2 (I : PCenterInstance ι κ) [Nonempty ι] [Nonempty κ]
    (hp : 1 ≤ I.p) :
    optValP2Prime I = optValP2 I := by
  obtain ⟨S₀, hS₀, hcard₀, _⟩ := exists_opt_facilitySet I hp
  obtain ⟨sol₀, hfeas₀, _⟩ := exists_feasibleP2Prime_of_facilitySet I hS₀ hcard₀
  have hnePrime : {r | ∃ sol, IsFeasibleP2Prime I sol ∧ objP2 I sol = r}.Nonempty :=
    ⟨objP2 I sol₀, ⟨sol₀, hfeas₀, rfl⟩⟩
  have hneP2 : {r | ∃ sol, IsFeasibleP2 I sol ∧ objP2 I sol = r}.Nonempty :=
    ⟨objP2 I sol₀, ⟨sol₀, hfeas₀.1, rfl⟩⟩
  have hbddP2 : BddBelow {r | ∃ sol, IsFeasibleP2 I sol ∧ objP2 I sol = r} := by
    refine ⟨sortedDist I 0, ?_⟩
    rintro _ ⟨sol, hfeas, rfl⟩
    exact objP2_ge_sortedDist_zero I hfeas.1
  apply le_antisymm
  · rw [optValP2Prime_def, optValP2_def]
    refine le_csInf hneP2 ?_
    rintro _ ⟨sol, hfeas, rfl⟩
    obtain ⟨S, hS, hcard, hrad⟩ := radius_le_objP2_of_feasibleP2 I hfeas
    obtain ⟨sol', hprime', hobj'⟩ := exists_feasibleP2Prime_of_facilitySet I hS hcard
    have hbddPrime : BddBelow {r | ∃ s, IsFeasibleP2Prime I s ∧ objP2 I s = r} := by
      refine ⟨sortedDist I 0, ?_⟩
      rintro _ ⟨s, hs, rfl⟩
      exact objP2_ge_sortedDist_zero I hs.1.1
    exact (csInf_le hbddPrime ⟨sol', hprime', rfl⟩).trans (hobj'.trans_le hrad)
  · rw [optValP2_def, optValP2Prime_def]
    exact csInf_le_csInf hbddP2 hnePrime fun _ ⟨sol, hprime, hr⟩ ↦ ⟨sol, hprime.1, hr⟩

/-- Formulation $(CP_1)$ is a valid MILP formulation of the $p$-center problem:
$v(CP_1) = v^*(P)$. -/
theorem optValCP1_eq_optRadius (I : PCenterInstance ι κ) [Nonempty ι] [Nonempty κ]
    (hp : 1 ≤ I.p) :
    optValCP1 I = optRadius I := by
  rw [optValCP1_eq_optValP2Prime, optValP2Prime_eq_optValP2 I hp, optValP2_eq_optRadius I hp]

/-- The linear programming relaxation of $(CP_1)$ yields the same lower bound as $(P_2)$:
$v(\overline{CP_1}) = v(\overline{P_2})$. -/
theorem optValCP1LP_eq_optValP2LP (I : PCenterInstance ι κ) [Nonempty ι] [Nonempty κ]
    (hp : 1 ≤ I.p) :
    optValCP1LP I = optValP2LP I := by
  rw [optValCP1LP_eq_optValP2PrimeLP, optValP2PrimeLP_eq_optValP2LP I hp]

end Formulations

end

end Papers.arxiv_2302_04591
