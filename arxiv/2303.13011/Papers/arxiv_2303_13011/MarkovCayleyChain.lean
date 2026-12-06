module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jung-Chao Ban, Wen-Guei Hu, Guan-Yu Lai,
   "The entropy structures of axial products on $\mathbb{N}^d$ and Trees", arXiv:2303.13011
   (v1), https://arxiv.org/abs/2303.13011v1. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2303_13011.Defs

/-!
# Maximal Generator-Chain Partition on Markov-Cayley Trees (`arXiv:2303.13011v1`, Section 4)

This module provides the shared maximal $f_c$-chain decomposition of $n$-balls
$\Delta_n^{\mathcal{T}_M}$ in Markov-Cayley trees $\mathcal{T}_M \subseteq \mathcal{T}_d$
used throughout Section 4 (`banaxialextension.tex` lines 571--711) of:
Jung-Chao Ban, Wen-Guei Hu, and Guan-Yu Lai,
*"The entropy structures of axial products on $\mathbb{N}^d$ and Trees"*, `arXiv:2303.13011v1`.

## Main results

* `sum_markovCayleyChainLen_eq_card_ball`: the maximal $f_c$-chains rooted at
  `markovCayleyChainRoots M c n` partition $\Delta_n^{\mathcal{T}_M}$.
* `markovCayleyProjCard_full_left` and `markovCayleyProjCard_full_right`: exact product
  formulas for $|\mathcal{P}(\Delta_n^{\mathcal{T}_M}, E \times X)|$ and
  $|\mathcal{P}(\Delta_n^{\mathcal{T}_M}, X \times E)|$.
* `card_markovCayleyBall_eq_sum_sphere`:
  $|\Delta_n^{\mathcal{T}_M}| = \sum_{k=0}^n |\mathcal{T}_k^{\mathcal{T}_M}|$.
-/

public section

noncomputable section

open Function Set SymbolicDynamics.FullShift
open scoped BigOperators

namespace Papers.arxiv_2303_13011

/-- Scoped decidable equality on `FreeMonoid (Fin d)` induced by list equality. -/
@[nolint defsWithUnderscore]
scoped instance instDecidableEqFreeMonoidFin {d : ℕ} : DecidableEq (FreeMonoid (Fin d)) :=
  fun u v ↦ decidable_of_iff (u.toList = v.toList) FreeMonoid.ext_iff.symm

/-! ### 1. Maximal generator-chain decomposition on Markov-Cayley trees -/

private def splitTrailingList {d : ℕ} (c : Fin d) : List (Fin d) → List (Fin d) × ℕ
  | [] => ([], 0)
  | a :: l =>
    let p := splitTrailingList c l
    if p.1.isEmpty ∧ a = c then ([], p.2 + 1)
    else (a :: p.1, p.2)

private theorem splitTrailingList_append_replicate {d : ℕ} (c : Fin d) :
    ∀ l : List (Fin d),
      (splitTrailingList c l).1 ++ List.replicate (splitTrailingList c l).2 c = l
  | [] => rfl
  | a :: l => by
    dsimp [splitTrailingList]
    have ih := splitTrailingList_append_replicate c l
    split_ifs with h
    · rcases h with ⟨hemp, ha⟩
      subst ha
      have hp1 : (splitTrailingList a l).1 = [] := List.isEmpty_iff.mp hemp
      rw [hp1, List.nil_append] at ih
      simp [List.replicate_succ, ih]
    · simp [List.cons_append, ih]

private theorem splitTrailingList_getLast_ne {d : ℕ} (c : Fin d) :
    ∀ l : List (Fin d), (splitTrailingList c l).1.getLast? ≠ some c
  | [] => by simp [splitTrailingList]
  | a :: l => by
    dsimp [splitTrailingList]
    have ih := splitTrailingList_getLast_ne c l
    split_ifs with h
    · simp
    · cases hp : (splitTrailingList c l).1 with
      | nil =>
        have hne : a ≠ c := fun ha ↦ h ⟨by simp [hp], ha⟩
        simp [hne]
      | cons b rest =>
        rw [hp] at ih
        simpa using ih

private theorem splitTrailingList_of_nil_replicate {d : ℕ} (c : Fin d) :
    ∀ k : ℕ, splitTrailingList c (List.replicate k c) = ([], k)
  | 0 => rfl
  | k + 1 => by
    rw [List.replicate_succ]
    dsimp [splitTrailingList]
    rw [splitTrailingList_of_nil_replicate c k]
    simp

private theorem splitTrailingList_eq_of_getLast_ne {d : ℕ} (c : Fin d) :
    ∀ (u : List (Fin d)) (_ : u.getLast? ≠ some c) (k : ℕ),
      splitTrailingList c (u ++ List.replicate k c) = (u, k)
  | [], _, k => splitTrailingList_of_nil_replicate c k
  | [a], hu, k => by
    have hac : a ≠ c := by simpa using hu
    dsimp [splitTrailingList]
    rw [splitTrailingList_of_nil_replicate c k]
    simp [hac]
  | a :: b :: rest, hu, k => by
    have hu' : (b :: rest).getLast? ≠ some c := by simpa using hu
    have ih := splitTrailingList_eq_of_getLast_ne c (b :: rest) hu' k
    rw [List.cons_append, splitTrailingList, ih]
    simp

theorem toList_of_pow {d : ℕ} (c : Fin d) :
    ∀ k : ℕ, ((FreeMonoid.of c) ^ k).toList = List.replicate k c
  | 0 => rfl
  | k + 1 => by
    rw [pow_succ', FreeMonoid.toList_mul, FreeMonoid.toList_of, toList_of_pow c k,
      List.replicate_succ]
    rfl

private def chainRootWord {d : ℕ} (c : Fin d) (w : FreeMonoid (Fin d)) : FreeMonoid (Fin d) :=
  FreeMonoid.ofList (splitTrailingList c w.toList).1

private def chainTailExp {d : ℕ} (c : Fin d) (w : FreeMonoid (Fin d)) : ℕ :=
  (splitTrailingList c w.toList).2

private theorem chainRootWord_mul_pow {d : ℕ} (c : Fin d) (w : FreeMonoid (Fin d)) :
    chainRootWord c w * (FreeMonoid.of c) ^ (chainTailExp c w) = w := by
  apply FreeMonoid.ext
  rw [FreeMonoid.toList_mul, chainRootWord, FreeMonoid.toList_ofList, toList_of_pow,
    chainTailExp, splitTrailingList_append_replicate]

private theorem chainRootWord_getLast_ne {d : ℕ} (c : Fin d) (w : FreeMonoid (Fin d)) :
    (chainRootWord c w).toList.getLast? ≠ some c := by
  rw [chainRootWord, FreeMonoid.toList_ofList]
  exact splitTrailingList_getLast_ne c w.toList

private theorem chainRootWord_of_mul_pow {d : ℕ} (c : Fin d) {u : FreeMonoid (Fin d)}
    (hu : u.toList.getLast? ≠ some c) (k : ℕ) :
    chainRootWord c (u * (FreeMonoid.of c) ^ k) = u := by
  apply FreeMonoid.ext
  rw [chainRootWord, FreeMonoid.toList_ofList, FreeMonoid.toList_mul, toList_of_pow,
    splitTrailingList_eq_of_getLast_ne c u.toList hu k]

private theorem chainTailExp_of_mul_pow {d : ℕ} (c : Fin d) {u : FreeMonoid (Fin d)}
    (hu : u.toList.getLast? ≠ some c) (k : ℕ) :
    chainTailExp c (u * (FreeMonoid.of c) ^ k) = k := by
  rw [chainTailExp, FreeMonoid.toList_mul, toList_of_pow,
    splitTrailingList_eq_of_getLast_ne c u.toList hu k]

/-- `IsMarkovCayleyList M` is prefix-closed: if `l₁ ++ l₂` is admissible with respect to `M`,
then `l₁` is admissible with respect to `M`. -/
theorem isMarkovCayleyList_of_append {d : ℕ} {M : Matrix (Fin d) (Fin d) ℕ}
    {l₁ l₂ : List (Fin d)} (h : IsMarkovCayleyList M (l₁ ++ l₂)) :
    IsMarkovCayleyList M l₁ := by
  induction l₁ with
  | nil => exact trivial
  | cons a rest ih =>
    cases rest with
    | nil => exact trivial
    | cons b tail =>
      rw [List.cons_append, List.cons_append, isMarkovCayleyList_cons_cons] at h
      exact ⟨h.1, ih h.2⟩

/-- `IsMarkovCayleyWord M` is prefix-closed under monoid multiplication. -/
theorem isMarkovCayleyWord_of_mul {d : ℕ} {M : Matrix (Fin d) (Fin d) ℕ}
    {u v : FreeMonoid (Fin d)} (h : IsMarkovCayleyWord M (u * v)) :
    IsMarkovCayleyWord M u :=
  isMarkovCayleyList_of_append (by simpa [isMarkovCayleyWord_def, FreeMonoid.toList_mul] using h)

/-- `markovCayleyBall M n` is prefix-closed under monoid multiplication. -/
theorem mem_markovCayleyBall_of_mul {d : ℕ} {M : Matrix (Fin d) (Fin d) ℕ} {n : ℕ}
    {u v : FreeMonoid (Fin d)} (h : u * v ∈ markovCayleyBall M n) :
    u ∈ markovCayleyBall M n := by
  rw [mem_markovCayleyBall] at h ⊢
  refine ⟨?_, isMarkovCayleyWord_of_mul h.2⟩
  have hlen : (u * v).toList.length = u.toList.length + v.toList.length := by
    rw [FreeMonoid.toList_mul, List.length_append]
  omega

/-- The set of maximal $f_c$-chain roots inside the $n$-ball $\Delta_n^{\mathcal{T}_M}$ of a
Markov-Cayley tree: words $u \in \Delta_n^{\mathcal{T}_M}$ whose last letter is not $c$
(`banaxialextension.tex` lines 587--595, 612--615, 656--659, 690--694). -/
@[nolint defsWithUnderscore]
def markovCayleyChainRoots {d : ℕ} (M : Matrix (Fin d) (Fin d) ℕ) (c : Fin d) (n : ℕ) :
    Finset (FreeMonoid (Fin d)) :=
  (markovCayleyBall M n).filter fun u ↦ u.toList.getLast? ≠ some c

/-- Membership characterization for `markovCayleyChainRoots M c n`. -/
@[simp]
theorem mem_markovCayleyChainRoots {d : ℕ} {M : Matrix (Fin d) (Fin d) ℕ} {c : Fin d} {n : ℕ}
    {u : FreeMonoid (Fin d)} :
    u ∈ markovCayleyChainRoots M c n ↔
      u ∈ markovCayleyBall M n ∧ u.toList.getLast? ≠ some c :=
  Finset.mem_filter

/-- The length of the maximal $f_c$-chain $\{u f_c^k \in \Delta_n^{\mathcal{T}_M} : k \ge 0\}$
starting at $u$ inside $\Delta_n^{\mathcal{T}_M}$. -/
@[nolint defsWithUnderscore]
def markovCayleyChainLen {d : ℕ} (M : Matrix (Fin d) (Fin d) ℕ) (c : Fin d) (n : ℕ)
    (u : FreeMonoid (Fin d)) : ℕ :=
  ((Finset.range (n + 1)).filter fun k ↦
    u * (FreeMonoid.of c) ^ k ∈ markovCayleyBall M n).card

private theorem filter_range_eq_range_card {P : ℕ → Prop} [DecidablePred P]
    (hdown : ∀ ⦃j k : ℕ⦄, j ≤ k → P k → P j) :
    ∀ N : ℕ, (Finset.range N).filter P = Finset.range (((Finset.range N).filter P).card)
  | 0 => by simp
  | N + 1 => by
    rw [Finset.range_add_one]
    by_cases hN : P N
    · have hall : (insert N (Finset.range N)).filter P = insert N (Finset.range N) := by
        rw [Finset.filter_eq_self]
        intro k hk
        rcases Finset.mem_insert.mp hk with rfl | hk'
        · exact hN
        · exact hdown (Nat.le_of_lt (Finset.mem_range.mp hk')) hN
      rw [hall, Finset.card_insert_of_notMem (by simp), Finset.card_range,
        ← Finset.range_add_one]
    · rw [Finset.filter_insert, ite_eq_right hN]
      exact filter_range_eq_range_card hdown N

/-- For any word $u$ and $k \in \mathbb{N}$, $u f_c^k \in \Delta_n^{\mathcal{T}_M}$ if and only if
$k < \mathrm{markovCayleyChainLen}\ M\ c\ n\ u$. -/
theorem mul_pow_mem_markovCayleyBall_iff {d : ℕ} (M : Matrix (Fin d) (Fin d) ℕ) (c : Fin d)
    (n : ℕ) (u : FreeMonoid (Fin d)) (k : ℕ) :
    u * (FreeMonoid.of c) ^ k ∈ markovCayleyBall M n ↔
      k < markovCayleyChainLen M c n u := by
  have hdown : ∀ ⦃j m : ℕ⦄, j ≤ m →
      u * (FreeMonoid.of c) ^ m ∈ markovCayleyBall M n →
        u * (FreeMonoid.of c) ^ j ∈ markovCayleyBall M n := by
    intro j m hjm hm
    have hsplit : u * (FreeMonoid.of c) ^ m =
        (u * (FreeMonoid.of c) ^ j) * (FreeMonoid.of c) ^ (m - j) := by
      rw [mul_assoc, ← pow_add, Nat.add_sub_of_le hjm]
    rw [hsplit] at hm
    exact mem_markovCayleyBall_of_mul hm
  have hrange := filter_range_eq_range_card hdown (n + 1)
  have hiff : k ∈ (Finset.range (n + 1)).filter
      (fun m ↦ u * (FreeMonoid.of c) ^ m ∈ markovCayleyBall M n) ↔
      k < markovCayleyChainLen M c n u := by
    rw [markovCayleyChainLen, ← Finset.mem_range, ← hrange]
  rw [← hiff, Finset.mem_filter, Finset.mem_range]
  refine ⟨fun h ↦ ⟨?_, h⟩, fun h ↦ h.2⟩
  have hlen := (mem_markovCayleyBall.mp h).1
  rw [FreeMonoid.toList_mul, List.length_append, toList_of_pow, List.length_replicate] at hlen
  omega

/-- Every chain root $u \in \mathrm{markovCayleyChainRoots}\ M\ c\ n$ has
$1 \le \mathrm{markovCayleyChainLen}\ M\ c\ n\ u \le n + 1$. -/
theorem markovCayleyChainLen_bounds {d : ℕ} {M : Matrix (Fin d) (Fin d) ℕ} {c : Fin d} {n : ℕ}
    {u : FreeMonoid (Fin d)} (hu : u ∈ markovCayleyChainRoots M c n) :
    1 ≤ markovCayleyChainLen M c n u ∧ markovCayleyChainLen M c n u ≤ n + 1 := by
  have hu0 : u * (FreeMonoid.of c) ^ 0 ∈ markovCayleyBall M n := by
    simpa using (mem_markovCayleyChainRoots.mp hu).1
  have hpos : 0 < markovCayleyChainLen M c n u :=
    (mul_pow_mem_markovCayleyBall_iff M c n u 0).mp hu0
  have hle : markovCayleyChainLen M c n u ≤ n + 1 := by
    unfold markovCayleyChainLen
    exact le_trans (Finset.card_filter_le _ _) (by rw [Finset.card_range])
  exact ⟨hpos, hle⟩

/-- The sum of `markovCayleyChainLen M c n u` over all chain roots
$u \in \mathrm{markovCayleyChainRoots}\ M\ c\ n$ equals $|\Delta_n^{\mathcal{T}_M}|$. -/
theorem sum_markovCayleyChainLen_eq_card_ball {d : ℕ} (M : Matrix (Fin d) (Fin d) ℕ)
    (c : Fin d) (n : ℕ) :
    ∑ u ∈ markovCayleyChainRoots M c n, markovCayleyChainLen M c n u =
      (markovCayleyBall M n).card := by
  have hsum :
      ∑ u ∈ markovCayleyChainRoots M c n, markovCayleyChainLen M c n u =
        ((markovCayleyChainRoots M c n).sigma
          (fun u ↦ Finset.range (markovCayleyChainLen M c n u))).card := by
    rw [Finset.card_sigma]
    simp
  rw [hsum]
  refine Finset.card_bij (fun p _ ↦ p.1 * (FreeMonoid.of c) ^ p.2) ?_ ?_ ?_
  · intro p hp
    rw [Finset.mem_sigma, Finset.mem_range] at hp
    exact (mul_pow_mem_markovCayleyBall_iff M c n p.1 p.2).mpr hp.2
  · intro p₁ hp₁ p₂ hp₂ heq
    rw [Finset.mem_sigma, mem_markovCayleyChainRoots] at hp₁ hp₂
    have hu : p₁.1 = p₂.1 := by
      have h1 := chainRootWord_of_mul_pow c hp₁.1.2 p₁.2
      have h2 := chainRootWord_of_mul_pow c hp₂.1.2 p₂.2
      rw [← h1, ← h2, heq]
    have hk : p₁.2 = p₂.2 := by
      have h1 := chainTailExp_of_mul_pow c hp₁.1.2 p₁.2
      have h2 := chainTailExp_of_mul_pow c hp₂.1.2 p₂.2
      rw [← h1, ← h2, heq]
    exact Sigma.ext hu (heq_of_eq hk)
  · intro w hw
    refine ⟨⟨chainRootWord c w, chainTailExp c w⟩, ?_, chainRootWord_mul_pow c w⟩
    rw [Finset.mem_sigma, mem_markovCayleyChainRoots, Finset.mem_range]
    have hmul : chainRootWord c w * (FreeMonoid.of c) ^ (chainTailExp c w) ∈
        markovCayleyBall M n := by
      rw [chainRootWord_mul_pow]; exact hw
    refine ⟨⟨mem_markovCayleyBall_of_mul hmul, chainRootWord_getLast_ne c w⟩,
      (mul_pow_mem_markovCayleyBall_iff M c n (chainRootWord c w) (chainTailExp c w)).mp hmul⟩

private theorem prefixBlocks_subword {A : Type*} {Y : Set (ℕ → A)}
    (hinv : MapsTo (shift (1 : ℕ)) Y Y) {M L : ℕ} (k₀ : ℕ) (hL : k₀ + L ≤ M)
    {w : Fin M → A} (hw : w ∈ prefixBlocks Y M) :
    (fun k : Fin L ↦ w ⟨k₀ + k.1, by omega⟩) ∈ prefixBlocks Y L := by
  rcases mem_prefixBlocks_iff.mp hw with ⟨x, hx, rfl⟩
  refine mem_prefixBlocks_iff.mpr ⟨shift k₀ x, mapsTo_shift_of_mapsTo_one hinv k₀ hx, ?_⟩
  ext k; simp [shift_apply]

private def evalMarkovChainBlocks {d : ℕ} {A : Type*} (M : Matrix (Fin d) (Fin d) ℕ)
    (c : Fin d) (Y : Set (ℕ → A)) (n : ℕ)
    (f : (u : markovCayleyChainRoots M c n) →
      prefixBlocks Y (markovCayleyChainLen M c n u.1))
    (w : markovCayleyBall M n) : A :=
  have hmul : chainRootWord c w.1 * (FreeMonoid.of c) ^ (chainTailExp c w.1) ∈
      markovCayleyBall M n := by
    rw [chainRootWord_mul_pow]; exact w.2
  have hroot : chainRootWord c w.1 ∈ markovCayleyChainRoots M c n :=
    mem_markovCayleyChainRoots.mpr ⟨mem_markovCayleyBall_of_mul hmul,
      chainRootWord_getLast_ne c w.1⟩
  have hexp : chainTailExp c w.1 < markovCayleyChainLen M c n (chainRootWord c w.1) :=
    (mul_pow_mem_markovCayleyBall_iff M c n (chainRootWord c w.1)
      (chainTailExp c w.1)).mp hmul
  (f ⟨chainRootWord c w.1, hroot⟩).1 ⟨chainTailExp c w.1, hexp⟩

private theorem evalMarkovChainBlocks_mul_pow {d : ℕ} {A : Type*}
    (M : Matrix (Fin d) (Fin d) ℕ) (c : Fin d) (Y : Set (ℕ → A)) (n : ℕ)
    (f : (u : markovCayleyChainRoots M c n) →
      prefixBlocks Y (markovCayleyChainLen M c n u.1))
    (u : markovCayleyChainRoots M c n) (k : ℕ)
    (hk : k < markovCayleyChainLen M c n u.1)
    (hw : u.1 * (FreeMonoid.of c) ^ k ∈ markovCayleyBall M n) :
    evalMarkovChainBlocks M c Y n f ⟨u.1 * (FreeMonoid.of c) ^ k, hw⟩ =
      (f u).1 ⟨k, hk⟩ := by
  dsimp [evalMarkovChainBlocks]
  have hu_ne : u.1.toList.getLast? ≠ some c := (mem_markovCayleyChainRoots.mp u.2).2
  have hroot_eq : chainRootWord c (u.1 * (FreeMonoid.of c) ^ k) = u.1 :=
    chainRootWord_of_mul_pow c hu_ne k
  have hexp_eq : chainTailExp c (u.1 * (FreeMonoid.of c) ^ k) = k :=
    chainTailExp_of_mul_pow c hu_ne k
  have hcongr : ∀ (v₁ v₂ : markovCayleyChainRoots M c n)
      (i₁ : Fin (markovCayleyChainLen M c n v₁.1))
      (i₂ : Fin (markovCayleyChainLen M c n v₂.1)),
      v₁ = v₂ → i₁.1 = i₂.1 → (f v₁).1 i₁ = (f v₂).1 i₂ := by
    rintro v₁ _ i₁ i₂ rfl hi
    exact congrArg (f v₁).1 (Fin.ext hi)
  exact hcongr _ u _ ⟨k, hk⟩ (Subtype.ext hroot_eq) hexp_eq

private def markovCayleyChainBlockEquiv {d : ℕ} {A : Type*} (M : Matrix (Fin d) (Fin d) ℕ)
    (c : Fin d) (Y : Set (ℕ → A)) (hY : Y.Nonempty) (hinv : MapsTo (shift (1 : ℕ)) Y Y)
    (Factors : Fin d → Set (ℕ → A)) (hc : Factors c = Y)
    (hother : ∀ i : Fin d, i ≠ c → Factors i = Set.univ) (n : ℕ) :
    markovCayleyBallBlocks M Factors n ≃
      ((u : markovCayleyChainRoots M c n) →
        prefixBlocks Y (markovCayleyChainLen M c n u.1)) where
  toFun p u :=
    ⟨fun k ↦ p.1 ⟨u.1 * (FreeMonoid.of c) ^ k.1,
        (mul_pow_mem_markovCayleyBall_iff M c n u.1 k.1).mpr k.2⟩, by
      have hp := congrArg (p.1 ∈ ·) (markovCayleyBallBlocks_def M Factors n) |>.mp p.2
      rw [← hc]
      exact hp u.1 c (markovCayleyChainLen M c n u.1)
        (fun k hk ↦ (mul_pow_mem_markovCayleyBall_iff M c n u.1 k).mpr hk)⟩
  invFun f :=
    ⟨evalMarkovChainBlocks M c Y n f, by
      rw [markovCayleyBallBlocks_def]
      obtain ⟨y₀, hy₀⟩ := hY
      have : Nonempty A := ⟨y₀ 0⟩
      intro g i L hb
      by_cases hic : i = c
      · subst hic
        rw [hc]
        by_cases hL0 : L = 0
        · subst hL0
          exact mem_prefixBlocks_iff.mpr ⟨y₀, hy₀, Subsingleton.elim _ _⟩
        · have hLpos : 0 < L := Nat.pos_of_ne_zero hL0
          have hg_mem : g ∈ markovCayleyBall M n := by simpa using hb 0 hLpos
          have hmul_g : chainRootWord i g * (FreeMonoid.of i) ^ (chainTailExp i g) ∈
              markovCayleyBall M n := by
            rw [chainRootWord_mul_pow]; exact hg_mem
          have hroot_g : chainRootWord i g ∈ markovCayleyChainRoots M i n :=
            mem_markovCayleyChainRoots.mpr ⟨mem_markovCayleyBall_of_mul hmul_g,
              chainRootWord_getLast_ne i g⟩
          have hbound : ∀ k < L,
              chainTailExp i g + k < markovCayleyChainLen M i n (chainRootWord i g) := by
            intro k hk
            apply (mul_pow_mem_markovCayleyBall_iff M i n (chainRootWord i g)
              (chainTailExp i g + k)).mp
            rw [pow_add, ← mul_assoc, chainRootWord_mul_pow]
            exact hb k hk
          have hle : chainTailExp i g + L ≤ markovCayleyChainLen M i n (chainRootWord i g) := by
            have hlast := hbound (L - 1) (by omega)
            omega
          convert prefixBlocks_subword hinv (chainTailExp i g) hle
            (f ⟨chainRootWord i g, hroot_g⟩).2 using 1
          ext ⟨k, hk⟩
          have hgk : g * (FreeMonoid.of i) ^ k =
              chainRootWord i g * (FreeMonoid.of i) ^ (chainTailExp i g + k) := by
            rw [pow_add, ← mul_assoc, chainRootWord_mul_pow]
          have hmem_gk : chainRootWord i g * (FreeMonoid.of i) ^ (chainTailExp i g + k) ∈
              markovCayleyBall M n := by
            rw [← hgk]; exact hb k hk
          have hcongr : (⟨g * (FreeMonoid.of i) ^ k, hb k hk⟩ : markovCayleyBall M n) =
              ⟨chainRootWord i g * (FreeMonoid.of i) ^ (chainTailExp i g + k), hmem_gk⟩ :=
            Subtype.ext hgk
          rw [hcongr]
          exact evalMarkovChainBlocks_mul_pow M i Y n f ⟨chainRootWord i g, hroot_g⟩
            (chainTailExp i g + k) (hbound k hk) hmem_gk
      · rw [hother i hic, prefixBlocks_univ]
        exact mem_univ _⟩
  left_inv p := by
    ext w
    dsimp [evalMarkovChainBlocks]
    exact congrArg p.1 (Subtype.ext (chainRootWord_mul_pow c w.1))
  right_inv f := by
    ext u ⟨k, hk⟩
    exact evalMarkovChainBlocks_mul_pow M c Y n f u k hk
      ((mul_pow_mem_markovCayleyBall_iff M c n u.1 k).mpr hk)

/-- **General maximal-chain factorization for $E \times X$ on a Markov-Cayley tree**
(`banaxialextension.tex` lines 593, 657, 692): for any $2 \times 2$ matrix $M$ and any
non-empty shift-invariant $1$-dimensional shift space $X \subseteq A^{\mathbb{N}}$,
$$|\mathcal{P}(\Delta_n^{\mathcal{T}_M}, E \times X)|
  = \prod_{u \in \mathrm{markovCayleyChainRoots}\ M\ 1\ n}
      |\mathcal{P}(\mathbb{Z}_{\mathrm{markovCayleyChainLen}\ M\ 1\ n\ u}, X)|.$$ -/
theorem markovCayleyProjCard_full_left {A : Type*} (M : Matrix (Fin 2) (Fin 2) ℕ)
    {X : Set (ℕ → A)} (hX : X.Nonempty) (hinv : MapsTo (shift (1 : ℕ)) X X) (n : ℕ) :
    markovCayleyProjCard M ![Set.univ, X] n =
      ∏ u ∈ markovCayleyChainRoots M 1 n,
        wordComplexity X (markovCayleyChainLen M 1 n u) := by
  have hequiv := markovCayleyChainBlockEquiv M 1 X hX hinv ![Set.univ, X] rfl
    (fun i hi ↦ by fin_cases i <;> first | rfl | exact absurd rfl hi) n
  rw [markovCayleyProjCard_def, Nat.card_congr hequiv, Nat.card_pi]
  rw [Finset.prod_coe_sort (markovCayleyChainRoots M 1 n)
    (fun u ↦ Nat.card (prefixBlocks X (markovCayleyChainLen M 1 n u)))]
  refine Finset.prod_congr rfl fun u _ ↦ ?_
  rw [wordComplexity_def]

/-- **General maximal-chain factorization for $X \times E$ on a Markov-Cayley tree**
(`banaxialextension.tex` line 614): for any $2 \times 2$ matrix $M$ and any non-empty
shift-invariant $1$-dimensional shift space $X \subseteq A^{\mathbb{N}}$,
$$|\mathcal{P}(\Delta_n^{\mathcal{T}_M}, X \times E)|
  = \prod_{u \in \mathrm{markovCayleyChainRoots}\ M\ 0\ n}
      |\mathcal{P}(\mathbb{Z}_{\mathrm{markovCayleyChainLen}\ M\ 0\ n\ u}, X)|.$$ -/
theorem markovCayleyProjCard_full_right {A : Type*} (M : Matrix (Fin 2) (Fin 2) ℕ)
    {X : Set (ℕ → A)} (hX : X.Nonempty) (hinv : MapsTo (shift (1 : ℕ)) X X) (n : ℕ) :
    markovCayleyProjCard M ![X, Set.univ] n =
      ∏ u ∈ markovCayleyChainRoots M 0 n,
        wordComplexity X (markovCayleyChainLen M 0 n u) := by
  have hequiv := markovCayleyChainBlockEquiv M 0 X hX hinv ![X, Set.univ] rfl
    (fun i hi ↦ by fin_cases i <;> first | rfl | exact absurd rfl hi) n
  rw [markovCayleyProjCard_def, Nat.card_congr hequiv, Nat.card_pi]
  rw [Finset.prod_coe_sort (markovCayleyChainRoots M 0 n)
    (fun u ↦ Nat.card (prefixBlocks X (markovCayleyChainLen M 0 n u)))]
  refine Finset.prod_congr rfl fun u _ ↦ ?_
  rw [wordComplexity_def]

/-- For any Markov-Cayley tree $\mathcal{T}_M$, $|\Delta_n^{\mathcal{T}_M}| =
\sum_{k=0}^n |\mathcal{T}_k^{\mathcal{T}_M}|$. -/
theorem card_markovCayleyBall_eq_sum_sphere {d : ℕ} (M : Matrix (Fin d) (Fin d) ℕ) :
    ∀ n : ℕ,
      (markovCayleyBall M n).card =
        ∑ k ∈ Finset.range (n + 1), (markovCayleySphere M k).card
  | 0 => by
    have heq : markovCayleyBall M 0 = markovCayleySphere M 0 := by
      ext w; simp
    simp [heq]
  | n + 1 => by
    have hsplit :
        markovCayleyBall M (n + 1) =
          markovCayleyBall M n ∪ markovCayleySphere M (n + 1) := by
      ext w
      rw [Finset.mem_union, mem_markovCayleyBall, mem_markovCayleyBall, mem_markovCayleySphere]
      constructor
      · rintro ⟨hlen, hmc⟩
        rcases Nat.lt_or_eq_of_le hlen with hlt | heq
        · exact Or.inl ⟨Nat.le_of_lt_succ hlt, hmc⟩
        · exact Or.inr ⟨heq, hmc⟩
      · rintro (⟨hlen, hmc⟩ | ⟨hlen, hmc⟩) <;> exact ⟨by omega, hmc⟩
    have hdisj : Disjoint (markovCayleyBall M n) (markovCayleySphere M (n + 1)) := by
      rw [Finset.disjoint_left]
      intro w hw1 hw2
      have h1 := (mem_markovCayleyBall.mp hw1).1
      have h2 := (mem_markovCayleySphere.mp hw2).1
      omega
    rw [hsplit, Finset.card_union_of_disjoint hdisj, card_markovCayleyBall_eq_sum_sphere M n,
      ← Finset.sum_range_succ]

end Papers.arxiv_2303_13011
