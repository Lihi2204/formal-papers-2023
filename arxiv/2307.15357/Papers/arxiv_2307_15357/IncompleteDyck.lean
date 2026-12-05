module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ying Wang, Guoce Xin, Yingrui Zhang,
   "Inverting the General Order Sweep Map", arXiv:2307.15357v1, https://arxiv.org/abs/2307.15357v1.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_15357.Tightness
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Incomplete General Dyck Paths and Bijectivity of `sweep` and `osweep`

Formalization of Section 5 of Ying Wang, Guoce Xin, and Yingrui Zhang,
*"Inverting the General Order Sweep Map"* (`arXiv:2307.15357v1`), proved under standard Lean
axioms.

## Main declarations

- `Papers.arxiv_2307_15357.IsIncompleteDyckPath`,
  `Papers.arxiv_2307_15357.IncompleteDyckPaths`: incomplete general Dyck paths starting at
  $(0, a)$ with $a = -\sum b_i > 0$, ending at $(N, 0)$, and remaining above the $x$-axis.
- `Papers.arxiv_2307_15357.prependRedArrow`, `Papers.arxiv_2307_15357.removeFirstStep`,
  `Papers.arxiv_2307_15357.MarkedDyckPaths`, `Papers.arxiv_2307_15357.incompleteDyckEquiv`:
  operators $\mathcal{A}$ and $\mathcal{A}^{-1}$ identifying $\mathcal{D}^o_B$ with
  $\mathcal{D}'^o_B$.
- `Papers.arxiv_2307_15357.liftPerm`, `Papers.arxiv_2307_15357.liftPermSeq`,
  `Papers.arxiv_2307_15357.osweepPerm_prependRedArrow`,
  `Papers.arxiv_2307_15357.osweep_prependRedArrow`: lifted permutation sequence $\phi'$ and
  conjugation $\mathrm{Osweep}^{\phi'} \circ \mathcal{A} = \mathcal{A} \circ \mathrm{Osweep}^\phi$.
- `Papers.arxiv_2307_15357.osweepIncomplete`,
  `Papers.arxiv_2307_15357.osweepIncomplete_bijective`,
  `Papers.arxiv_2307_15357.osweepIncompleteEquiv`: Theorem 19, bijectivity of $\mathrm{Osweep}$
  on $\mathcal{D}^o_B$.
- `Papers.arxiv_2307_15357.sweepIncomplete`,
  `Papers.arxiv_2307_15357.sweepIncomplete_bijective`,
  `Papers.arxiv_2307_15357.sweepIncompleteEquiv`,
  `Papers.arxiv_2307_15357.invOSweepIncomplete`: Theorem 18 and explicit inversion algorithm for
  $\mathcal{D}^o_B$.
- `Papers.arxiv_2307_15357.fig8_incomplete_witness`: non-vacuity witness on Figure 8
  (`X-SweepInterchargeGraph3.png`).

## Source correspondence

- `arXiv:2307.15357v1` (`1_OrderSweepGeneral.tex`), Section 5 (`\label{s-apply}`,
  lines 662--722) and Figure 8 (`X-SweepInterchargeGraph3.png`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2307_15357

/-! ### 1. Incomplete General Dyck Paths -/

/-- A path $P = (b_1, \dots, b_N)$ is an incomplete general Dyck path if its starting level
$a = -(b_1 + \dots + b_N)$ is strictly positive and all starting levels
$r_i = a + b_1 + \dots + b_{i-1}$ are nonnegative (equivalently $a + b_1 + \dots + b_k \ge 0$ for
all $0 \le k \le N$). -/
def IsIncompleteDyckPath {N : ℕ} (P : Fin N → ℤ) : Prop :=
  0 < startLevel P ∧ ∀ i : Fin N, 0 ≤ pathRank P i

@[simp]
theorem isIncompleteDyckPath_iff {N : ℕ} (P : Fin N → ℤ) :
    IsIncompleteDyckPath P ↔ 0 < startLevel P ∧ ∀ i : Fin N, 0 ≤ pathRank P i := by rfl

instance instDecidableIsIncompleteDyckPath {N : ℕ} (P : Fin N → ℤ) :
    Decidable (IsIncompleteDyckPath P) :=
  decidable_of_iff _ (isIncompleteDyckPath_iff P).symm

theorem IsIncompleteDyckPath.startLevel_pos {N : ℕ} {P : Fin N → ℤ}
    (hP : IsIncompleteDyckPath P) : 0 < startLevel P :=
  hP.1

theorem IsIncompleteDyckPath.sum_neg {N : ℕ} {P : Fin N → ℤ}
    (hP : IsIncompleteDyckPath P) : ∑ i : Fin N, P i < 0 := by
  have h := hP.1
  rw [startLevel_def] at h
  omega

theorem IsIncompleteDyckPath.pathRank_nonneg {N : ℕ} {P : Fin N → ℤ}
    (hP : IsIncompleteDyckPath P) (i : Fin N) : 0 ≤ pathRank P i :=
  hP.2 i

theorem IsIncompleteDyckPath.prefixSum_add_nonneg {N : ℕ} {P : Fin N → ℤ}
    (hP : IsIncompleteDyckPath P) (k : ℕ) : 0 ≤ startLevel P + prefixSum P k := by
  by_cases hk : k < N
  · have h := hP.2 ⟨k, hk⟩
    rw [pathRank_def] at h
    exact h
  · have heq : prefixSum P k = ∑ i : Fin N, P i := by
      simp only [prefixSum_def]
      have hfilter : (Finset.univ.filter fun i : Fin N ↦ (i : ℕ) < k) = Finset.univ := by
        ext i; simp; omega
      rw [hfilter]
    rw [heq, startLevel_def]
    omega

theorem IsIncompleteDyckPath.pos_length {N : ℕ} {P : Fin N → ℤ}
    (hP : IsIncompleteDyckPath P) : 0 < N := by
  by_contra h0
  have hN : N = 0 := by omega
  subst hN
  have hs := hP.1
  rw [startLevel_def, Finset.univ_eq_empty, Finset.sum_empty, neg_zero] at hs
  omega

/-- The finite type $\mathcal{D}^o_B$ of incomplete general Dyck paths of multiset type `B`. -/
abbrev IncompleteDyckPaths (B : Multiset ℤ) : Type :=
  {P : Fin B.card → ℤ // pathType P = B ∧ IsIncompleteDyckPath P}

/-- For any multiset `B`, the collection of incomplete general Dyck paths of type `B` is finite. -/
theorem finite_incompleteDyckPaths (B : Multiset ℤ) : Finite (IncompleteDyckPaths B) := by
  have hinj : Function.Injective (fun P : IncompleteDyckPaths B ↦ fun i : Fin B.card ↦
      (⟨P.1 i, by
        have hmem : P.1 i ∈ pathType P.1 := by
          simp only [pathType_def, Multiset.mem_map, Finset.mem_val, Finset.mem_univ, true_and]
          exact ⟨i, rfl⟩
        rw [P.2.1] at hmem
        exact Multiset.mem_toFinset.mpr hmem⟩ : B.toFinset)) := by
    intro P Q hPQ
    ext i
    exact congrArg Subtype.val (congrFun hPQ i)
  exact Finite.of_injective _ hinj

/-- Any nonempty `IncompleteDyckPaths B` satisfies `B.sum < 0`. -/
theorem sum_neg_of_nonempty_incompleteDyckPaths {B : Multiset ℤ}
    (h : Nonempty (IncompleteDyckPaths B)) : B.sum < 0 := by
  obtain ⟨P⟩ := h
  rw [← P.2.1, sum_pathType]
  exact P.2.2.sum_neg

/-! ### 2. Operators $\mathcal{A}$ and $\mathcal{A}^{-1}$ -/

/-- Operator $\mathcal{A}$: prepends the red arrow $(1, a)$ with $a = -(b_1 + \dots + b_N)$ before
the first step of `P`. -/
def prependRedArrow {N : ℕ} (P : Fin N → ℤ) : Fin (N + 1) → ℤ :=
  Fin.cons (startLevel P) P

theorem prependRedArrow_def {N : ℕ} (P : Fin N → ℤ) :
    prependRedArrow P = Fin.cons (startLevel P) P := by rfl

@[simp]
theorem prependRedArrow_zero {N : ℕ} (P : Fin N → ℤ) :
    prependRedArrow P 0 = startLevel P := by rfl

@[simp]
theorem prependRedArrow_succ {N : ℕ} (P : Fin N → ℤ) (i : Fin N) :
    prependRedArrow P i.succ = P i := by rfl

/-- Operator $\mathcal{A}^{-1}$: removes the first step of a path of length `N + 1`. -/
def removeFirstStep {N : ℕ} (D : Fin (N + 1) → ℤ) : Fin N → ℤ :=
  Fin.tail D

theorem removeFirstStep_def {N : ℕ} (D : Fin (N + 1) → ℤ) :
    removeFirstStep D = Fin.tail D := by rfl

@[simp]
theorem removeFirstStep_apply {N : ℕ} (D : Fin (N + 1) → ℤ) (i : Fin N) :
    removeFirstStep D i = D i.succ := by rfl

@[simp]
theorem removeFirstStep_prependRedArrow {N : ℕ} (P : Fin N → ℤ) :
    removeFirstStep (prependRedArrow P) = P := by
  ext i; rfl

theorem sum_prependRedArrow {N : ℕ} (P : Fin N → ℤ) :
    ∑ i : Fin (N + 1), prependRedArrow P i = 0 := by
  rw [Fin.sum_univ_succ]
  simp [prependRedArrow_zero, prependRedArrow_succ, startLevel_def]

theorem isFreePath_prependRedArrow {N : ℕ} (P : Fin N → ℤ) :
    IsFreePath (prependRedArrow P) :=
  (isFreePath_iff _).mpr (sum_prependRedArrow P)

theorem startLevel_removeFirstStep_of_isFreePath {N : ℕ} {D : Fin (N + 1) → ℤ}
    (hfree : IsFreePath D) :
    startLevel (removeFirstStep D) = D 0 := by
  rw [startLevel_def, removeFirstStep_def]
  have hsum : D 0 + ∑ i : Fin N, Fin.tail D i = ∑ i : Fin (N + 1), D i :=
    (Fin.sum_univ_succ D).symm
  rw [(isFreePath_iff D).mp hfree] at hsum
  omega

theorem prependRedArrow_removeFirstStep {N : ℕ} {D : Fin (N + 1) → ℤ}
    (hfree : IsFreePath D) :
    prependRedArrow (removeFirstStep D) = D := by
  ext i
  refine Fin.cases ?_ (fun j ↦ ?_) i
  · rw [prependRedArrow_zero, startLevel_removeFirstStep_of_isFreePath hfree]
  · rw [prependRedArrow_succ, removeFirstStep_apply]

theorem prefixSum_prependRedArrow_succ {N : ℕ} (P : Fin N → ℤ) :
    ∀ {k : ℕ}, k ≤ N → prefixSum (prependRedArrow P) (k + 1) = startLevel P + prefixSum P k
  | 0, _ => by
    rw [prefixSum_succ (prependRedArrow P) (Nat.succ_pos N), prefixSum_zero, prefixSum_zero,
      zero_add, add_zero]
    exact prependRedArrow_zero P
  | m + 1, hm => by
    have hmN : m < N := hm
    rw [prefixSum_succ (prependRedArrow P) (Nat.succ_lt_succ hmN),
      prefixSum_prependRedArrow_succ P (Nat.le_of_succ_le hm),
      prefixSum_succ P hmN]
    have hsucc : prependRedArrow P ⟨m + 1, Nat.succ_lt_succ hmN⟩ = P ⟨m, hmN⟩ :=
      prependRedArrow_succ P ⟨m, hmN⟩
    rw [hsucc]
    ring

@[simp]
theorem pathRank_prependRedArrow_zero {N : ℕ} (P : Fin N → ℤ) :
    pathRank (prependRedArrow P) 0 = 0 := by
  rw [pathRank_def, startLevel_def, sum_prependRedArrow, neg_zero, Fin.val_zero, prefixSum_zero,
    add_zero]

@[simp]
theorem pathRank_prependRedArrow_succ {N : ℕ} (P : Fin N → ℤ) (i : Fin N) :
    pathRank (prependRedArrow P) i.succ = pathRank P i := by
  rw [pathRank_def, startLevel_def, sum_prependRedArrow, neg_zero, zero_add, Fin.val_succ,
    prefixSum_prependRedArrow_succ P i.2.le, ← pathRank_def]

theorem isDyckPath_prependRedArrow {N : ℕ} {P : Fin N → ℤ} (hP : IsIncompleteDyckPath P) :
    IsDyckPath (prependRedArrow P) := by
  rw [isDyckPath_iff]
  refine ⟨sum_prependRedArrow P, fun i ↦ ?_⟩
  refine Fin.cases ?_ (fun j ↦ ?_) i
  · rw [Fin.val_zero, prefixSum_zero]
  · rw [Fin.val_succ, prefixSum_prependRedArrow_succ P j.2.le, ← pathRank_def]
    exact hP.pathRank_nonneg j

theorem isIncompleteDyckPath_removeFirstStep {N : ℕ} {D : Fin (N + 1) → ℤ}
    (hD : IsDyckPath D) (h0 : 0 < D 0) :
    IsIncompleteDyckPath (removeFirstStep D) := by
  rw [isIncompleteDyckPath_iff]
  refine ⟨?_, fun i ↦ ?_⟩
  · rw [startLevel_removeFirstStep_of_isFreePath hD.isFreePath]
    exact h0
  · have heq := prependRedArrow_removeFirstStep hD.isFreePath
    have hrank := pathRank_prependRedArrow_succ (removeFirstStep D) i
    rw [heq] at hrank
    rw [← hrank, hD.pathRank_eq_prefixSum]
    exact ((isDyckPath_iff D).mp hD).2 i.succ

@[simp]
theorem pathType_cons {N : ℕ} (a : ℤ) (P : Fin N → ℤ) :
    pathType (Fin.cons a P) = a ::ₘ pathType P := by
  rw [pathType_def, pathType_def]
  have huniv : (Finset.univ : Finset (Fin (N + 1))) =
      insert 0 (Finset.univ.map (Fin.succEmb N)) := by
    ext x
    refine Fin.cases ?_ (fun j ↦ ?_) x <;> simp
  have hnot : (0 : Fin (N + 1)) ∉ Finset.univ.map (Fin.succEmb N) := by simp
  rw [huniv, Finset.insert_val_of_notMem hnot, Multiset.map_cons, Fin.cons_zero,
    Finset.map_val, Multiset.map_map]
  congr 1

theorem pathType_prependRedArrow {N : ℕ} (P : Fin N → ℤ) :
    pathType (prependRedArrow P) = startLevel P ::ₘ pathType P :=
  pathType_cons (startLevel P) P

theorem pathType_prependRedArrow_of_eq {B : Multiset ℤ} {P : Fin B.card → ℤ}
    (htype : pathType P = B) :
    pathType (prependRedArrow P) = (-B.sum) ::ₘ B := by
  rw [pathType_prependRedArrow, startLevel_def, ← sum_pathType P, htype]

theorem pathType_removeFirstStep_of_eq {B : Multiset ℤ} {D : Fin (B.card + 1) → ℤ}
    (htype : pathType D = (-B.sum) ::ₘ B) (h0 : D 0 = -B.sum) :
    pathType (removeFirstStep D) = B := by
  have hcons : Fin.cons (D 0) (removeFirstStep D) = D := by
    ext i
    refine Fin.cases rfl (fun j ↦ rfl) i
  have hm : D 0 ::ₘ pathType (removeFirstStep D) = (-B.sum) ::ₘ B := by
    rw [← pathType_cons, hcons, htype]
  rw [h0] at hm
  exact (Multiset.cons_inj_right (-B.sum)).mp hm

/-- The image $\mathcal{D}'^o_B = \{\mathcal{A}(D^o) \mid D^o \in \mathcal{D}^o_B\}$ inside
general Dyck paths of type `(-B.sum) ::ₘ B`, consisting of Dyck paths of that type whose first
step equals `-B.sum` (with `B.sum < 0`). -/
abbrev MarkedDyckPaths (B : Multiset ℤ) : Type :=
  {D : Fin (B.card + 1) → ℤ //
    pathType D = (-B.sum) ::ₘ B ∧ IsDyckPath D ∧ D 0 = -B.sum ∧ B.sum < 0}

/-- Equivalence $\mathcal{A} : \mathcal{D}^o_B \simeq \mathcal{D}'^o_B$ between incomplete Dyck
paths of type `B` and marked Dyck paths of type `(-B.sum) ::ₘ B`. -/
def incompleteDyckEquiv (B : Multiset ℤ) : IncompleteDyckPaths B ≃ MarkedDyckPaths B where
  toFun D :=
    ⟨prependRedArrow D.1,
      pathType_prependRedArrow_of_eq D.2.1,
      isDyckPath_prependRedArrow D.2.2,
      by
        have hs : (pathType D.1).sum = B.sum := congrArg Multiset.sum D.2.1
        rw [prependRedArrow_zero, startLevel_def, ← sum_pathType D.1, hs],
      by
        have hs : (pathType D.1).sum = B.sum := congrArg Multiset.sum D.2.1
        rw [← hs, sum_pathType D.1]
        exact D.2.2.sum_neg⟩
  invFun D :=
    ⟨removeFirstStep D.1,
      pathType_removeFirstStep_of_eq D.2.1 D.2.2.2.1,
      isIncompleteDyckPath_removeFirstStep D.2.2.1 (by rw [D.2.2.2.1]; omega)⟩
  left_inv D := Subtype.ext (removeFirstStep_prependRedArrow D.1)
  right_inv D := Subtype.ext (prependRedArrow_removeFirstStep D.2.2.1.isFreePath)

@[simp]
theorem incompleteDyckEquiv_apply (B : Multiset ℤ) (D : IncompleteDyckPaths B) :
    (incompleteDyckEquiv B D).1 = prependRedArrow D.1 := by rfl

@[simp]
theorem incompleteDyckEquiv_symm_apply (B : Multiset ℤ) (D : MarkedDyckPaths B) :
    ((incompleteDyckEquiv B).symm D).1 = removeFirstStep D.1 := by rfl

theorem mem_markedDyckPaths_iff_exists {B : Multiset ℤ} (D : Fin (B.card + 1) → ℤ) :
    (pathType D = (-B.sum) ::ₘ B ∧ IsDyckPath D ∧ D 0 = -B.sum ∧ B.sum < 0) ↔
      ∃ D₀ : IncompleteDyckPaths B, prependRedArrow D₀.1 = D := by
  refine ⟨fun h ↦ ⟨(incompleteDyckEquiv B).symm ⟨D, h⟩, ?_⟩, ?_⟩
  · have heq := congrArg Subtype.val ((incompleteDyckEquiv B).apply_symm_apply ⟨D, h⟩)
    rw [incompleteDyckEquiv_apply] at heq
    exact heq
  · rintro ⟨D₀, rfl⟩
    exact (incompleteDyckEquiv B D₀).2

/-! ### 3. Lifted Permutation Sequence $\phi'$ and Conjugation Identity -/

/-- Lift a permutation $\sigma \in \mathfrak{S}_k$ to $\mathfrak{S}_{k+1}$ by fixing `0` and
acting as $\sigma$ shifted by `+1` on `1, ..., k` (`j.succ ↦ (σ j).succ`). -/
def liftPerm {k : ℕ} (σ : Equiv.Perm (Fin k)) : Equiv.Perm (Fin (k + 1)) where
  toFun := Fin.cases 0 (fun j ↦ (σ j).succ)
  invFun := Fin.cases 0 (fun j ↦ (σ.symm j).succ)
  left_inv := Fin.cases rfl (fun j ↦ by simp)
  right_inv := Fin.cases rfl (fun j ↦ by simp)

@[simp]
theorem liftPerm_zero {k : ℕ} (σ : Equiv.Perm (Fin k)) : liftPerm σ 0 = 0 := by rfl

@[simp]
theorem liftPerm_succ {k : ℕ} (σ : Equiv.Perm (Fin k)) (j : Fin k) :
    liftPerm σ j.succ = (σ j).succ := by rfl

@[simp]
theorem liftPerm_symm {k : ℕ} (σ : Equiv.Perm (Fin k)) :
    (liftPerm σ).symm = liftPerm σ.symm := by rfl

/-- The lifted permutation sequence $\phi'$ associated to $\phi$, where $\phi'_{k+1}$ fixes index
`0` (the prepended arrow) and acts by $\phi_k$ on the remaining `k` rank-`0` arrows. -/
def liftPermSeq (φ : PermSeq) : PermSeq
  | 0 => 1
  | k + 1 => liftPerm (φ k)

@[simp]
theorem liftPermSeq_zero (φ : PermSeq) : liftPermSeq φ 0 = 1 := by rfl

@[simp]
theorem liftPermSeq_succ (φ : PermSeq) (k : ℕ) :
    liftPermSeq φ (k + 1) = liftPerm (φ k) := by rfl

private lemma strictMono_fin_eq_id {k : ℕ} {g : Fin k → Fin k} (hg : StrictMono g) :
    g = id := by
  have hge : ∀ n : ℕ, (hn : n < k) → n ≤ (g ⟨n, hn⟩ : ℕ) := by
    intro n
    induction n with
    | zero => intro _; exact Nat.zero_le _
    | succ m ih =>
      intro hm
      have h1 : m ≤ (g ⟨m, Nat.lt_of_succ_lt hm⟩ : ℕ) := ih (Nat.lt_of_succ_lt hm)
      have h2 : (g ⟨m, Nat.lt_of_succ_lt hm⟩ : ℕ) < (g ⟨m + 1, hm⟩ : ℕ) :=
        hg (Fin.mk_lt_mk.mpr (Nat.lt_succ_self m))
      omega
  have hle : ∀ d : ℕ, ∀ n : ℕ, (hn : n < k) → k - 1 - n = d → (g ⟨n, hn⟩ : ℕ) ≤ n := by
    intro d
    induction d with
    | zero =>
      intro n hn hd
      have hval : (g ⟨n, hn⟩ : ℕ) < k := (g ⟨n, hn⟩).2
      omega
    | succ d' ih =>
      intro n hn hd
      have hnext : n + 1 < k := by omega
      have h1 : (g ⟨n + 1, hnext⟩ : ℕ) ≤ n + 1 := ih (n + 1) hnext (by omega)
      have h2 : (g ⟨n, hn⟩ : ℕ) < (g ⟨n + 1, hnext⟩ : ℕ) :=
        hg (Fin.mk_lt_mk.mpr (Nat.lt_succ_self n))
      omega
  funext x
  exact Fin.ext (Nat.le_antisymm (hle (k - 1 - x.1) x.1 x.2 rfl) (hge x.1 x.2))

theorem zeroRankSet_prependRedArrow {N : ℕ} (P : Fin N → ℤ) :
    zeroRankSet (prependRedArrow P) = insert 0 ((zeroRankSet P).map (Fin.succEmb N)) := by
  ext x
  refine Fin.cases ?_ (fun j ↦ ?_) x
  · simp [mem_zeroRankSet]
  · simp only [mem_zeroRankSet, pathRank_prependRedArrow_succ, Finset.mem_insert,
      Fin.succ_ne_zero, Finset.mem_map, false_or]
    refine ⟨fun h ↦ ⟨j, h, rfl⟩, fun ⟨a, ha, haeq⟩ ↦ ?_⟩
    exact (Fin.succ_inj.mp haeq) ▸ ha

theorem zeroRankCard_prependRedArrow {N : ℕ} (P : Fin N → ℤ) :
    zeroRankCard (prependRedArrow P) = zeroRankCard P + 1 := by
  rw [zeroRankCard_def, zeroRankCard_def, zeroRankSet_prependRedArrow]
  have hnot : (0 : Fin (N + 1)) ∉ (zeroRankSet P).map (Fin.succEmb N) := by
    simp only [Finset.mem_map, mem_zeroRankSet, not_exists, not_and]
    intro a _
    exact Fin.succ_ne_zero a
  rw [Finset.card_insert_of_notMem hnot, Finset.card_map]

private def zeroRankLiftFun {N : ℕ} (P : Fin N → ℤ) :
    Fin (zeroRankCard P + 1) → zeroRankSet (prependRedArrow P) :=
  Fin.cases ⟨0, (mem_zeroRankSet (prependRedArrow P) 0).mpr (pathRank_prependRedArrow_zero P)⟩
    fun m ↦ ⟨(zeroRankEnum P m).1.succ,
      (mem_zeroRankSet (prependRedArrow P) _).mpr
        ((pathRank_prependRedArrow_succ P _).trans ((mem_zeroRankSet P _).mp (zeroRankEnum P m).2))⟩

private def zeroRankLiftInv {N : ℕ} (P : Fin N → ℤ) :
    zeroRankSet (prependRedArrow P) → Fin (zeroRankCard P + 1) := fun x ↦
  if h0 : x.1 = 0 then 0
  else
    let j := x.1.pred h0
    have hj : j ∈ zeroRankSet P := by
      rw [mem_zeroRankSet, ← pathRank_prependRedArrow_succ P j, Fin.succ_pred]
      exact (mem_zeroRankSet (prependRedArrow P) x.1).mp x.2
    ((zeroRankEnum P).symm ⟨j, hj⟩).succ

private lemma zeroRankLiftFun_strictMono {N : ℕ} (P : Fin N → ℤ) :
    StrictMono (zeroRankLiftFun P) := by
  intro a b hab
  refine Fin.cases (fun b hab ↦ ?_) (fun a' b hab ↦ ?_) a b hab
  · refine Fin.cases (fun h ↦ absurd h (lt_irrefl _)) (fun b' _ ↦ ?_) b hab
    exact Subtype.mk_lt_mk.mpr (Fin.succ_pos _)
  · refine Fin.cases (fun h ↦ absurd h (Fin.not_lt_zero _)) (fun b' h ↦ ?_) b hab
    have hlt : a' < b' := Fin.succ_lt_succ_iff.mp h
    exact Subtype.mk_lt_mk.mpr (Fin.succ_lt_succ_iff.mpr ((zeroRankEnum P).strictMono hlt))

private def zeroRankLiftIso {N : ℕ} (P : Fin N → ℤ) :
    Fin (zeroRankCard P + 1) ≃o zeroRankSet (prependRedArrow P) where
  toFun := zeroRankLiftFun P
  invFun := zeroRankLiftInv P
  left_inv m := by
    refine Fin.cases ?_ (fun j ↦ ?_) m
    · simp [zeroRankLiftFun, zeroRankLiftInv]
    · simp only [zeroRankLiftFun, zeroRankLiftInv, Fin.cases_succ,
        dite_eq_right (Fin.succ_ne_zero _), Fin.pred_succ]
      congr 1
      exact (zeroRankEnum P).symm_apply_apply j
  right_inv x := by
    rcases x with ⟨x, hx⟩
    by_cases h0 : x = 0
    · subst h0
      simp [zeroRankLiftFun, zeroRankLiftInv]
    · simp only [zeroRankLiftInv, dite_eq_right h0, zeroRankLiftFun, Fin.cases_succ]
      ext
      simp [(zeroRankEnum P).apply_symm_apply _]
  map_rel_iff' := (zeroRankLiftFun_strictMono P).le_iff_le

private lemma zeroRankEnum_prependRedArrow_eq {N : ℕ} (P : Fin N → ℤ) :
    zeroRankEnum (prependRedArrow P) =
      (Fin.castOrderIso (zeroRankCard_prependRedArrow P)).trans (zeroRankLiftIso P) := by
  let D := prependRedArrow P
  let e := (Fin.castOrderIso (zeroRankCard_prependRedArrow P)).trans (zeroRankLiftIso P)
  have hid : (fun x ↦ (zeroRankEnum D).symm (e x)) = id :=
    strictMono_fin_eq_id ((zeroRankEnum D).symm.strictMono.comp e.strictMono)
  refine DFunLike.ext _ _ fun x ↦ ?_
  have hfx := congrArg (zeroRankEnum D) (congrFun hid x)
  dsimp only [Function.comp_apply, id_eq] at hfx
  rw [OrderIso.apply_symm_apply] at hfx
  exact hfx.symm

private lemma zeroRankEnum_symm_prependRedArrow_zero {N : ℕ} (P : Fin N → ℤ)
    (h0 : (0 : Fin (N + 1)) ∈ zeroRankSet (prependRedArrow P)) :
    (zeroRankEnum (prependRedArrow P)).symm ⟨0, h0⟩ =
      Fin.cast (zeroRankCard_prependRedArrow P).symm 0 := by
  apply (zeroRankEnum (prependRedArrow P)).injective
  rw [OrderIso.apply_symm_apply, zeroRankEnum_prependRedArrow_eq, OrderIso.trans_apply,
    Fin.castOrderIso_apply, Fin.cast_cast, Fin.cast_eq_self]
  rfl

private lemma zeroRankEnum_symm_prependRedArrow_succ {N : ℕ} (P : Fin N → ℤ) {i : Fin N}
    (hi : i.succ ∈ zeroRankSet (prependRedArrow P))
    (hiP : i ∈ zeroRankSet P) :
    (zeroRankEnum (prependRedArrow P)).symm ⟨i.succ, hi⟩ =
      Fin.cast (zeroRankCard_prependRedArrow P).symm (((zeroRankEnum P).symm ⟨i, hiP⟩).succ) := by
  apply (zeroRankEnum (prependRedArrow P)).injective
  rw [OrderIso.apply_symm_apply, zeroRankEnum_prependRedArrow_eq, OrderIso.trans_apply,
    Fin.castOrderIso_apply, Fin.cast_cast, Fin.cast_eq_self]
  refine Subtype.ext ?_
  simp [zeroRankLiftIso, zeroRankLiftFun]

private lemma liftPerm_cast_symm_zero {k : ℕ} (φ : PermSeq) {k' : ℕ} (hk : k' = k + 1)
    (u : Fin k') (hu : u.1 = 0) :
    (((liftPermSeq φ k').symm u) : ℕ) = 0 := by
  subst hk
  have hu0 : u = 0 := Fin.ext hu
  subst hu0
  rw [liftPermSeq_succ, liftPerm_symm, liftPerm_zero, Fin.val_zero]

private lemma liftPerm_cast_symm_succ {k : ℕ} (φ : PermSeq) {k' : ℕ} (hk : k' = k + 1)
    (u : Fin k') (v : Fin k) (huv : u.1 = v.1 + 1) :
    (((liftPermSeq φ k').symm u) : ℕ) = (((φ k).symm v) : ℕ) + 1 := by
  subst hk
  have huv' : u = v.succ := Fin.ext huv
  subst huv'
  rw [liftPermSeq_succ, liftPerm_symm, liftPerm_succ, Fin.val_succ]

private lemma osweepKey_lift_zero {N : ℕ} (φ : PermSeq) (P : Fin N → ℤ) :
    osweepKey (liftPermSeq φ) (prependRedArrow P) 0 = toLex (0, toLex (0, 0)) := by
  let D := prependRedArrow P
  have h0D : pathRank D 0 = 0 := pathRank_prependRedArrow_zero P
  rw [osweepKey_def]
  split_ifs with h0
  · have hz0 := zeroRankEnum_symm_prependRedArrow_zero P ((mem_zeroRankSet D 0).mpr h0)
    rw [liftPerm_cast_symm_zero φ (zeroRankCard_prependRedArrow P) _ (congrArg Fin.val hz0),
      sweepRankGroup_of_nonneg (by rw [h0D]), h0D]
  · exact absurd h0D h0

private lemma osweepKey_lift_succ {N : ℕ} (φ : PermSeq) {P : Fin N → ℤ}
    (hP : ∀ i : Fin N, 0 ≤ pathRank P i) (i : Fin N) :
    osweepKey (liftPermSeq φ) (prependRedArrow P) i.succ =
      toLex (0, toLex (pathRank P i,
        if h0 : pathRank P i = 0 then
          (((φ (zeroRankCard P)).symm
            ((zeroRankEnum P).symm ⟨i, (mem_zeroRankSet P i).mpr h0⟩)) : ℕ) + 1
        else
          (Fin.rev i : ℕ))) := by
  let D := prependRedArrow P
  have hrD : pathRank D i.succ = pathRank P i := pathRank_prependRedArrow_succ P i
  rw [osweepKey_def]
  split_ifs with hD hP0 hP0
  · have hzi := zeroRankEnum_symm_prependRedArrow_succ P ((mem_zeroRankSet D _).mpr hD)
      ((mem_zeroRankSet P i).mpr hP0)
    rw [liftPerm_cast_symm_succ φ (zeroRankCard_prependRedArrow P) _ _ (congrArg Fin.val hzi),
      sweepRankGroup_of_nonneg (by rw [hrD]; exact hP i), hrD]
    rfl
  · exact absurd (hrD.symm.trans hD) hP0
  · exact absurd (hrD.trans hP0) hD
  · rw [sweepRankGroup_of_nonneg (by rw [hrD]; exact hP i), hrD]
    have hrev : (Fin.rev i.succ : ℕ) = (Fin.rev i : ℕ) := by simp [Fin.val_rev]
    rw [hrev]

/-- Under `∀ i, 0 ≤ pathRank P i`, the sorting permutation of `osweep (liftPermSeq φ)` on
`prependRedArrow P` is `liftPerm (osweepPerm φ P)`. -/
theorem osweepPerm_prependRedArrow {N : ℕ} (φ : PermSeq) {P : Fin N → ℤ}
    (hP : ∀ i : Fin N, 0 ≤ pathRank P i) :
    osweepPerm (liftPermSeq φ) (prependRedArrow P) = liftPerm (osweepPerm φ P) := by
  symm
  refine eq_osweepPerm_of_strictMono ?_
  intro x y hxy
  let σ := osweepPerm φ P
  refine Fin.cases (fun y hxy ↦ ?_) (fun a y hxy ↦ ?_) x y hxy
  · refine Fin.cases (fun h ↦ absurd h (lt_irrefl _)) (fun b _ ↦ ?_) y hxy
    rw [Function.comp_apply, Function.comp_apply, liftPerm_zero, liftPerm_succ,
      osweepKey_lift_zero, osweepKey_lift_succ φ hP]
    refine Prod.Lex.lt_iff.mpr (Or.inr ⟨rfl, Prod.Lex.lt_iff.mpr ?_⟩)
    rcases lt_or_eq_of_le (hP (σ b)) with hpos | hr0
    · exact Or.inl hpos
    · refine Or.inr ⟨hr0, ?_⟩
      dsimp only [ofLex_toLex]
      rw [dite_eq_left hr0.symm]
      exact Nat.succ_pos _
  · refine Fin.cases (fun h ↦ absurd h (Fin.not_lt_zero _)) (fun b hxy ↦ ?_) y hxy
    have hab : a < b := Fin.succ_lt_succ_iff.mp hxy
    have hos := strictMono_osweepKey_comp_osweepPerm φ P hab
    simp only [Function.comp_apply, osweepKey_def, sweepRankGroup_of_nonneg (hP _)] at hos
    rcases Prod.Lex.lt_iff.mp hos with h1 | ⟨_, h2⟩
    · dsimp only [ofLex_toLex] at h1; omega
    · rw [Function.comp_apply, Function.comp_apply, liftPerm_succ, liftPerm_succ,
        osweepKey_lift_succ φ hP, osweepKey_lift_succ φ hP]
      refine Prod.Lex.lt_iff.mpr (Or.inr ⟨rfl, Prod.Lex.lt_iff.mpr ?_⟩)
      rcases Prod.Lex.lt_iff.mp h2 with hr | ⟨hr, htie⟩
      · exact Or.inl hr
      · refine Or.inr ⟨hr, ?_⟩
        dsimp only [ofLex_toLex] at hr htie ⊢
        by_cases ha0 : pathRank P (σ a) = 0
        · have hb0 : pathRank P (σ b) = 0 := hr.symm.trans ha0
          rw [dite_eq_left ha0, dite_eq_left hb0] at htie ⊢
          exact Nat.succ_lt_succ htie
        · have hb0 : pathRank P (σ b) ≠ 0 := hr ▸ ha0
          rw [dite_eq_right ha0, dite_eq_right hb0] at htie ⊢
          exact htie

/-- Conjugation identity $\mathrm{Osweep}^{\phi'}(\mathcal{A}(P)) =
\mathcal{A}(\mathrm{Osweep}^\phi(P))$ whenever all starting ranks of `P` are nonnegative. -/
theorem osweep_prependRedArrow {N : ℕ} (φ : PermSeq) {P : Fin N → ℤ}
    (hP : ∀ i : Fin N, 0 ≤ pathRank P i) :
    osweep (liftPermSeq φ) (prependRedArrow P) = prependRedArrow (osweep φ P) := by
  ext i
  rw [osweep_apply, osweepPerm_prependRedArrow φ hP]
  refine Fin.cases ?_ (fun j ↦ ?_) i
  · rw [liftPerm_zero, prependRedArrow_zero, prependRedArrow_zero, startLevel_def, startLevel_def,
      sum_osweep]
  · rw [liftPerm_succ, prependRedArrow_succ, prependRedArrow_succ, osweep_apply]

/-- Conjugation identity for the classical sweep map:
$\mathrm{Osweep}^{\phi'}(\mathcal{A}(P)) = \mathcal{A}(\mathrm{sweep}(P))$ with
$\phi'_{k+1} = 1\,(k+1)\,k\,\cdots\,2$ (`liftPermSeq revPermSeq`). -/
theorem osweep_liftRevPermSeq_prependRedArrow {N : ℕ} {P : Fin N → ℤ}
    (hP : ∀ i : Fin N, 0 ≤ pathRank P i) :
    osweep (liftPermSeq revPermSeq) (prependRedArrow P) = prependRedArrow (sweep P) := by
  rw [osweep_prependRedArrow revPermSeq hP, osweep_revPermSeq_eq_sweep]

/-! ### 4. Bijectivity of `sweep` and `osweep` on Incomplete Dyck Paths -/

theorem isIncompleteDyckPath_osweep_of_isIncompleteDyckPath {N : ℕ} (φ : PermSeq)
    {P : Fin N → ℤ} (hP : IsIncompleteDyckPath P) :
    IsIncompleteDyckPath (osweep φ P) := by
  have hdyck : IsDyckPath (prependRedArrow (osweep φ P)) := by
    rw [← osweep_prependRedArrow φ hP.pathRank_nonneg]
    exact isDyckPath_osweep_of_isDyckPath (liftPermSeq φ) (isDyckPath_prependRedArrow hP)
  have h0 : 0 < (prependRedArrow (osweep φ P)) 0 := by
    rw [prependRedArrow_zero, startLevel_def, sum_osweep, ← startLevel_def]
    exact hP.startLevel_pos
  simpa using isIncompleteDyckPath_removeFirstStep hdyck h0

theorem isIncompleteDyckPath_sweep_of_isIncompleteDyckPath {N : ℕ} {P : Fin N → ℤ}
    (hP : IsIncompleteDyckPath P) :
    IsIncompleteDyckPath (sweep P) := by
  rw [← osweep_revPermSeq_eq_sweep]
  exact isIncompleteDyckPath_osweep_of_isIncompleteDyckPath revPermSeq hP

/-- The Order sweep map restricted as a self-map on `IncompleteDyckPaths B`. -/
def osweepIncomplete (φ : PermSeq) {B : Multiset ℤ} (D : IncompleteDyckPaths B) :
    IncompleteDyckPaths B :=
  ⟨osweep φ D.1, by rw [pathType_osweep, D.2.1],
    isIncompleteDyckPath_osweep_of_isIncompleteDyckPath φ D.2.2⟩

@[simp]
theorem osweepIncomplete_coe (φ : PermSeq) {B : Multiset ℤ} (D : IncompleteDyckPaths B) :
    (osweepIncomplete φ D).1 = osweep φ D.1 := by rfl

/-- The classical sweep map restricted as a self-map on `IncompleteDyckPaths B`. -/
def sweepIncomplete {B : Multiset ℤ} (D : IncompleteDyckPaths B) : IncompleteDyckPaths B :=
  ⟨sweep D.1, by rw [pathType_sweep, D.2.1],
    isIncompleteDyckPath_sweep_of_isIncompleteDyckPath D.2.2⟩

@[simp]
theorem sweepIncomplete_coe {B : Multiset ℤ} (D : IncompleteDyckPaths B) :
    (sweepIncomplete D).1 = sweep D.1 := by rfl

theorem sweepIncomplete_eq_osweepIncomplete_revPermSeq (B : Multiset ℤ) :
    (sweepIncomplete (B := B)) = osweepIncomplete revPermSeq (B := B) := by
  funext D
  ext i
  rw [sweepIncomplete_coe, osweepIncomplete_coe, osweep_revPermSeq_eq_sweep]

private lemma finite_dyckPathsOfLen (N : ℕ) (M : Multiset ℤ) :
    Finite {P : Fin N → ℤ // pathType P = M ∧ IsDyckPath P} := by
  let S := {P : Fin N → ℤ // pathType P = M ∧ IsDyckPath P}
  have hinj : Function.Injective (fun P : S ↦ fun i : Fin N ↦
      (⟨P.1 i, by
        have hmem : P.1 i ∈ pathType P.1 := by
          simp only [pathType_def, Multiset.mem_map, Finset.mem_val, Finset.mem_univ, true_and]
          exact ⟨i, rfl⟩
        rw [P.2.1] at hmem
        exact Multiset.mem_toFinset.mpr hmem⟩ : M.toFinset)) := by
    intro P Q hPQ
    ext i
    exact congrArg Subtype.val (congrFun hPQ i)
  exact Finite.of_injective _ hinj

/-- On length-`N` Dyck paths of fixed multiset type `M`, `osweep ψ` is bijective and inverted by
`invOSweep ψ`. -/
private lemma osweep_inj_of_pathType_eq {N : ℕ} (ψ : PermSeq) {D₁ D₂ : Fin N → ℤ}
    (h1 : IsDyckPath D₁) (h2 : IsDyckPath D₂) (htype : pathType D₁ = pathType D₂)
    (heq : osweep ψ D₁ = osweep ψ D₂) :
    D₁ = D₂ := by
  let M := pathType D₁
  let S := {P : Fin N → ℤ // pathType P = M ∧ IsDyckPath P}
  have : Finite S := finite_dyckPathsOfLen N M
  let f : S → S := fun P ↦ ⟨osweep ψ P.1, by rw [pathType_osweep, P.2.1],
    isDyckPath_osweep_of_isDyckPath ψ P.2.2⟩
  have hsurj : Function.Surjective f := fun Q ↦
    ⟨⟨invOSweep ψ Q.1, by rw [pathType_invOSweep ψ Q.2.2, Q.2.1],
      isDyckPath_invOSweep ψ Q.2.2⟩, Subtype.ext (osweep_invOSweep_eq ψ Q.2.2)⟩
  have hinj : Function.Injective f := Finite.injective_iff_surjective.mpr hsurj
  have hSub := hinj (a₁ := ⟨D₁, rfl, h1⟩) (a₂ := ⟨D₂, htype.symm, h2⟩) (Subtype.ext heq)
  exact congrArg Subtype.val hSub

private lemma invOSweep_osweep_eq {N : ℕ} (ψ : PermSeq) {D : Fin N → ℤ} (hD : IsDyckPath D) :
    invOSweep ψ (osweep ψ D) = D :=
  osweep_inj_of_pathType_eq ψ (isDyckPath_invOSweep ψ (isDyckPath_osweep_of_isDyckPath ψ hD))
    hD (by rw [pathType_invOSweep ψ (isDyckPath_osweep_of_isDyckPath ψ hD), pathType_osweep])
    (osweep_invOSweep_eq ψ (isDyckPath_osweep_of_isDyckPath ψ hD))

/-- Conjugated Order sweep map on `MarkedDyckPaths B`, matching `osweep (liftPermSeq φ)`. -/
def osweepMarked (φ : PermSeq) {B : Multiset ℤ} (D : MarkedDyckPaths B) :
    MarkedDyckPaths B :=
  incompleteDyckEquiv B (osweepIncomplete φ ((incompleteDyckEquiv B).symm D))

theorem osweepMarked_coe (φ : PermSeq) {B : Multiset ℤ} (D : MarkedDyckPaths B) :
    (osweepMarked φ D).1 = osweep (liftPermSeq φ) D.1 := by
  rw [osweepMarked, incompleteDyckEquiv_apply, osweepIncomplete_coe,
    incompleteDyckEquiv_symm_apply,
    ← osweep_prependRedArrow φ (isIncompleteDyckPath_removeFirstStep D.2.2.1
      (by rw [D.2.2.2.1]; omega)).pathRank_nonneg,
    prependRedArrow_removeFirstStep D.2.2.1.isFreePath]

/-- For any multiset `B` of integers (in particular with `B.sum < 0`) and any permutation
sequence `φ`, the Order sweep map `osweepIncomplete φ` is a bijection on
`IncompleteDyckPaths B`. -/
theorem osweepIncomplete_bijective (φ : PermSeq) (B : Multiset ℤ) :
    Function.Bijective (osweepIncomplete φ (B := B)) := by
  have : Finite (IncompleteDyckPaths B) := finite_incompleteDyckPaths B
  rw [← Finite.injective_iff_bijective]
  intro D₁ D₂ heq
  have h1 := congrArg Subtype.val heq
  rw [osweepIncomplete_coe, osweepIncomplete_coe] at h1
  have hpre : osweep (liftPermSeq φ) (prependRedArrow D₁.1) =
      osweep (liftPermSeq φ) (prependRedArrow D₂.1) := by
    rw [osweep_prependRedArrow φ D₁.2.2.pathRank_nonneg,
      osweep_prependRedArrow φ D₂.2.2.pathRank_nonneg, h1]
  have hinj := osweep_inj_of_pathType_eq (liftPermSeq φ)
    (isDyckPath_prependRedArrow D₁.2.2) (isDyckPath_prependRedArrow D₂.2.2)
    (by rw [pathType_prependRedArrow_of_eq D₁.2.1, pathType_prependRedArrow_of_eq D₂.2.1])
    hpre
  exact Subtype.ext (by
    have hrem := congrArg removeFirstStep hinj
    rwa [removeFirstStep_prependRedArrow, removeFirstStep_prependRedArrow] at hrem)

/-- Bundled equivalence `IncompleteDyckPaths B ≃ IncompleteDyckPaths B` induced by the Order
sweep bijection. -/
noncomputable def osweepIncompleteEquiv (φ : PermSeq) (B : Multiset ℤ) :
    IncompleteDyckPaths B ≃ IncompleteDyckPaths B :=
  Equiv.ofBijective (osweepIncomplete φ (B := B)) (osweepIncomplete_bijective φ B)

/-- For any multiset `B` of integers (in particular with `B.sum < 0`), the classical sweep map
`sweepIncomplete` is a bijection on `IncompleteDyckPaths B`. -/
theorem sweepIncomplete_bijective (B : Multiset ℤ) :
    Function.Bijective (sweepIncomplete (B := B)) := by
  rw [sweepIncomplete_eq_osweepIncomplete_revPermSeq]
  exact osweepIncomplete_bijective revPermSeq B

/-- Bundled equivalence `IncompleteDyckPaths B ≃ IncompleteDyckPaths B` induced by the classical
sweep bijection. -/
noncomputable def sweepIncompleteEquiv (B : Multiset ℤ) :
    IncompleteDyckPaths B ≃ IncompleteDyckPaths B :=
  Equiv.ofBijective (sweepIncomplete (B := B)) (sweepIncomplete_bijective B)

/-- Explicit inversion algorithm for `osweepIncomplete φ`: prepend the red arrow $(1, a)$, apply
`invOSweep (liftPermSeq φ)`, and remove the initial step. -/
def invOSweepIncomplete (φ : PermSeq) {B : Multiset ℤ} (P : IncompleteDyckPaths B) :
    IncompleteDyckPaths B :=
  let D := invOSweep (liftPermSeq φ) (prependRedArrow P.1)
  ⟨removeFirstStep D,
    by
      obtain ⟨D₀, hD₀⟩ := (osweepIncomplete_bijective φ B).2 P
      have hinv : D = prependRedArrow D₀.1 := by
        dsimp only [D]
        have h1 : osweep (liftPermSeq φ) (prependRedArrow D₀.1) = prependRedArrow P.1 := by
          rw [osweep_prependRedArrow φ D₀.2.2.pathRank_nonneg, ← osweepIncomplete_coe φ D₀,
            hD₀]
        rw [← h1, invOSweep_osweep_eq (liftPermSeq φ) (isDyckPath_prependRedArrow D₀.2.2)]
      rw [hinv, removeFirstStep_prependRedArrow]
      exact D₀.2.1,
    by
      obtain ⟨D₀, hD₀⟩ := (osweepIncomplete_bijective φ B).2 P
      have hinv : D = prependRedArrow D₀.1 := by
        dsimp only [D]
        have h1 : osweep (liftPermSeq φ) (prependRedArrow D₀.1) = prependRedArrow P.1 := by
          rw [osweep_prependRedArrow φ D₀.2.2.pathRank_nonneg, ← osweepIncomplete_coe φ D₀,
            hD₀]
        rw [← h1, invOSweep_osweep_eq (liftPermSeq φ) (isDyckPath_prependRedArrow D₀.2.2)]
      rw [hinv, removeFirstStep_prependRedArrow]
      exact D₀.2.2⟩

@[simp]
theorem invOSweepIncomplete_coe (φ : PermSeq) {B : Multiset ℤ} (P : IncompleteDyckPaths B) :
    (invOSweepIncomplete φ P).1 =
      removeFirstStep (invOSweep (liftPermSeq φ) (prependRedArrow P.1)) := by rfl

theorem osweepIncomplete_invOSweepIncomplete (φ : PermSeq) {B : Multiset ℤ}
    (P : IncompleteDyckPaths B) :
    osweepIncomplete φ (invOSweepIncomplete φ P) = P := by
  obtain ⟨D₀, rfl⟩ := (osweepIncomplete_bijective φ B).2 P
  ext i
  rw [osweepIncomplete_coe, invOSweepIncomplete_coe]
  have h1 : osweep (liftPermSeq φ) (prependRedArrow D₀.1) =
      prependRedArrow (osweepIncomplete φ D₀).1 := by
    rw [osweep_prependRedArrow φ D₀.2.2.pathRank_nonneg, osweepIncomplete_coe]
  rw [← h1, invOSweep_osweep_eq (liftPermSeq φ) (isDyckPath_prependRedArrow D₀.2.2),
    removeFirstStep_prependRedArrow, osweepIncomplete_coe]

theorem invOSweepIncomplete_osweepIncomplete (φ : PermSeq) {B : Multiset ℤ}
    (D : IncompleteDyckPaths B) :
    invOSweepIncomplete φ (osweepIncomplete φ D) = D :=
  (osweepIncomplete_bijective φ B).1 (osweepIncomplete_invOSweepIncomplete φ _)

/-! ### 5. Non-Vacuity Witness on Figure 8 (`X-SweepInterchargeGraph3.png`) -/

private lemma prefixSum_eq_range_sum {N : ℕ} (P : Fin N → ℤ) {k : ℕ} (hk : k ≤ N) :
    prefixSum P k = ((List.range k).map fun i ↦ if h : i < N then P ⟨i, h⟩ else 0).sum := by
  induction k with
  | zero => simp
  | succ m ih =>
    have hm : m < N := hk
    rw [prefixSum_succ P hm, ih (Nat.le_of_succ_le hk), List.range_succ, List.map_append,
      List.sum_append]
    simp [hm]

private lemma pathRank_eq_range_sum {N : ℕ} (P : Fin N → ℤ) (i : Fin N) :
    pathRank P i =
      -((List.range N).map fun j ↦ if h : j < N then P ⟨j, h⟩ else 0).sum +
        ((List.range i.1).map fun j ↦ if h : j < N then P ⟨j, h⟩ else 0).sum := by
  rw [pathRank_def, startLevel_def, ← prefixSum_length P, prefixSum_eq_range_sum P le_rfl,
    prefixSum_eq_range_sum P i.2.le]

/-- Non-vacuity witness: `D⁰ = ![-3, 4, -3, -1, 2, 2, -4]` is an incomplete general Dyck path
with `B.sum = -3 < 0`, `sweep D⁰ = ![2, 4, -1, 2, -3, -4, -3]`, and
`osweep (liftPermSeq revPermSeq) (prependRedArrow D⁰)` equals `prependRedArrow (sweep D⁰)`. -/
theorem fig8_incomplete_witness :
    let D₀ : Fin 7 → ℤ := ![-3, 4, -3, -1, 2, 2, -4]
    IsIncompleteDyckPath D₀ ∧
      (pathType D₀).sum = -3 ∧
      sweep D₀ = ![2, 4, -1, 2, -3, -4, -3] ∧
      osweep (liftPermSeq revPermSeq) (prependRedArrow D₀) = prependRedArrow (sweep D₀) := by
  intro D₀
  have hsum : ∑ i : Fin 7, D₀ i = -3 := by
    rw [← prefixSum_length D₀, prefixSum_eq_range_sum D₀ le_rfl]
    decide
  have hinc : IsIncompleteDyckPath D₀ := by
    rw [isIncompleteDyckPath_iff]
    refine ⟨by rw [startLevel_def, hsum]; norm_num, fun i ↦ ?_⟩
    rw [pathRank_eq_range_sum]
    fin_cases i <;> decide
  have hrank : ∀ i : Fin 7, pathRank D₀ i = (![3, 0, 4, 1, 0, 2, 4] : Fin 7 → ℤ) i := by
    intro i
    rw [pathRank_eq_range_sum]
    fin_cases i <;> decide
  let σ : Equiv.Perm (Fin 7) :=
    { toFun := ![4, 1, 3, 5, 0, 6, 2]
      invFun := ![4, 1, 6, 2, 0, 3, 5]
      left_inv := fun i ↦ by fin_cases i <;> decide
      right_inv := fun i ↦ by fin_cases i <;> decide }
  have hstrict : StrictMono (sweepKey D₀ ∘ σ) := by
    intro a b hab
    rw [Function.comp_apply, Function.comp_apply, sweepKey_def, sweepKey_def, hrank, hrank]
    have hnonneg : ∀ x : Fin 7, 0 ≤ (![3, 0, 4, 1, 0, 2, 4] : Fin 7 → ℤ) x := by
      intro x; fin_cases x <;> decide
    rw [sweepRankGroup_of_nonneg (hnonneg _), sweepRankGroup_of_nonneg (hnonneg _)]
    refine Prod.Lex.lt_iff.mpr (Or.inr ⟨rfl, ?_⟩)
    fin_cases a <;> fin_cases b <;> revert hab <;> decide
  have hperm : sweepPerm D₀ = σ := (eq_sweepPerm_of_strictMono hstrict).symm
  have hsweep : sweep D₀ = ![2, 4, -1, 2, -3, -4, -3] := by
    ext i
    rw [sweep_apply, hperm]
    fin_cases i <;> decide
  refine ⟨hinc, by rw [sum_pathType, hsum], hsweep, ?_⟩
  exact osweep_liftRevPermSeq_prependRedArrow hinc.pathRank_nonneg

end Papers.arxiv_2307_15357
