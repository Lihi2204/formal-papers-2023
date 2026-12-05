module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vesna Iršič, Sandi Klavžar, Elif Tan,
   "Generalized Pell graphs", arXiv:2307.13317 (v2), https://arxiv.org/abs/2307.13317. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Set.Card
public import Papers.arxiv_2307_13317.RadiusDiameter

/-!
# Center of Generalized Pell Graphs $\Pi_{n,k}$

This module defines the three word families $\Theta_n(k)$, $\Phi_n(a, b)$, and $\Psi_n(a, b)$,
and establishes the even-$k$ half of **Theorem 4.2** (`thm:center`, `main.tex:588-603`) from
`arXiv:2307.13317v2` for all even $k \ge 2$ and $n \ge 2$:
1. Exact characterization $C(\Pi_{n,k}) = \Theta_n(k)$.
2. Induced subgraph isomorphism $\Pi_{n,k}[C(\Pi_{n,k})] \cong \Gamma_n$.
3. Exact center cardinality $|C(\Pi_{n,k})| = F_{n+2}$.

The odd-$k$ cases of Theorem 4.2 are proved in `Papers.«arxiv-2307.13317».CenterOdd`.

All proofs use only standard Lean axioms.
-/

public section

namespace Papers.arxiv_2307_13317

open SimpleGraph Finset

/-! ### 1. The Three Center Families $\Theta_n(k)$, $\Phi_n(a, b)$, $\Psi_n(a, b)$ -/

/-- The family $\Theta_n(k)$ (`main.tex:582`): generalized Pell strings over
$\{k/2 - 1, k/2\}$ with no two consecutive occurrences of $k/2 - 1$. -/
def thetaSet (n k : ℕ) : Set (KPellString n k) :=
  {t | (∀ i : Fin n, (t.1 i).val = k / 2 - 1 ∨ (t.1 i).val = k / 2) ∧
    ∀ (i : Fin n) (hi : i.val + 1 < n),
      ¬ ((t.1 i).val = k / 2 - 1 ∧ (t.1 ⟨i.val + 1, hi⟩).val = k / 2 - 1)}

theorem mem_thetaSet_iff {n k : ℕ} {t : KPellString n k} :
    t ∈ thetaSet n k ↔
      (∀ i : Fin n, (t.1 i).val = k / 2 - 1 ∨ (t.1 i).val = k / 2) ∧
      ∀ (i : Fin n) (hi : i.val + 1 < n),
        ¬ ((t.1 i).val = k / 2 - 1 ∧ (t.1 ⟨i.val + 1, hi⟩).val = k / 2 - 1) := by
  unfold thetaSet; exact Iff.rfl

/-- The family $\Phi_n(a, b)$ (`main.tex:584`, for even $n$): generalized Pell strings of
length $n$ whose pair-partition consists of pairs in $\{aa, ab, ba\}$ with no $ba$ appearing
before $ab$. -/
def phiSet (n k : ℕ) (a b : ℕ) : Set (KPellString n k) :=
  {t | (∀ i (hi : 2 * i + 1 < n),
        let x := (t.1 ⟨2 * i, by omega⟩).val
        let y := (t.1 ⟨2 * i + 1, hi⟩).val
        (x = a ∧ y = a) ∨ (x = a ∧ y = b) ∨ (x = b ∧ y = a)) ∧
    ∀ i j (hij : i < j) (hj : 2 * j + 1 < n),
      ¬ ((t.1 ⟨2 * i, by omega⟩).val = b ∧ (t.1 ⟨2 * i + 1, by omega⟩).val = a ∧
         (t.1 ⟨2 * j, by omega⟩).val = a ∧ (t.1 ⟨2 * j + 1, hj⟩).val = b)}

theorem mem_phiSet_iff {n k a b : ℕ} {t : KPellString n k} :
    t ∈ phiSet n k a b ↔
      (∀ i (hi : 2 * i + 1 < n),
        let x := (t.1 ⟨2 * i, by omega⟩).val
        let y := (t.1 ⟨2 * i + 1, hi⟩).val
        (x = a ∧ y = a) ∨ (x = a ∧ y = b) ∨ (x = b ∧ y = a)) ∧
      ∀ i j (hij : i < j) (hj : 2 * j + 1 < n),
        ¬ ((t.1 ⟨2 * i, by omega⟩).val = b ∧ (t.1 ⟨2 * i + 1, by omega⟩).val = a ∧
           (t.1 ⟨2 * j, by omega⟩).val = a ∧ (t.1 ⟨2 * j + 1, hj⟩).val = b) := by
  unfold phiSet; exact Iff.rfl

/-- The family $\Psi_n(a, b)$ (`main.tex:586`, for odd $n$): generalized Pell strings of
length $n$ over $\{a, b\}$ that start and end with $a$, contain no $bb$, and have all maximal
runs of $a$s of odd length. -/
def psiSet (n k : ℕ) (a b : ℕ) : Set (KPellString n k) :=
  {t | (∀ i : Fin n, (t.1 i).val = a ∨ (t.1 i).val = b) ∧
    (∀ h0 : 0 < n, (t.1 ⟨0, h0⟩).val = a) ∧
    (∀ hlast : 0 < n, (t.1 ⟨n - 1, by omega⟩).val = a) ∧
    (∀ (i : Fin n) (hi : i.val + 1 < n),
      ¬ ((t.1 i).val = b ∧ (t.1 ⟨i.val + 1, hi⟩).val = b)) ∧
    (∀ (i j : ℕ) (hij : i ≤ j) (hj : j < n),
      (∀ r, i ≤ r → ∀ _hr2 : r ≤ j, (t.1 ⟨r, by omega⟩).val = a) →
      (∀ hi0 : 0 < i, (t.1 ⟨i - 1, by omega⟩).val ≠ a) →
      (∀ hj1 : j + 1 < n, (t.1 ⟨j + 1, hj1⟩).val ≠ a) →
      (j - i + 1) % 2 = 1)}

theorem mem_psiSet_iff {n k a b : ℕ} {t : KPellString n k} :
    t ∈ psiSet n k a b ↔
      (∀ i : Fin n, (t.1 i).val = a ∨ (t.1 i).val = b) ∧
      (∀ h0 : 0 < n, (t.1 ⟨0, h0⟩).val = a) ∧
      (∀ hlast : 0 < n, (t.1 ⟨n - 1, by omega⟩).val = a) ∧
      (∀ (i : Fin n) (hi : i.val + 1 < n),
        ¬ ((t.1 i).val = b ∧ (t.1 ⟨i.val + 1, hi⟩).val = b)) ∧
      (∀ (i j : ℕ) (hij : i ≤ j) (hj : j < n),
        (∀ r, i ≤ r → ∀ _hr2 : r ≤ j, (t.1 ⟨r, by omega⟩).val = a) →
        (∀ hi0 : 0 < i, (t.1 ⟨i - 1, by omega⟩).val ≠ a) →
        (∀ hj1 : j + 1 < n, (t.1 ⟨j + 1, hj1⟩).val ≠ a) →
        (j - i + 1) % 2 = 1) := by
  unfold psiSet; exact Iff.rfl

/-- Equivalent even-index characterization of $\Psi_n(a, b)$ for odd $n$ and $a \ne b$:
a word over $\{a, b\}$ lies in $\Psi_n(a, b)$ iff every even-indexed entry equals $a$. -/
theorem mem_psiSet_iff_even_eq_a {n k a b : ℕ} (hno : Odd n) (hab : a ≠ b)
    {t : KPellString n k} :
    t ∈ psiSet n k a b ↔
      (∀ i : Fin n, (t.1 i).val = a ∨ (t.1 i).val = b) ∧
      ∀ i : Fin n, i.val % 2 = 0 → (t.1 i).val = a := by
  have hnodd : n % 2 = 1 := by rcases hno with ⟨m, rfl⟩; omega
  rw [mem_psiSet_iff]
  constructor
  · rintro ⟨hab_mem, hstart, _, hnobb, hruns⟩
    refine ⟨hab_mem, ?_⟩
    suffices ∀ m, ∀ hi : m < n, m % 2 = 0 → (t.1 ⟨m, hi⟩).val = a from
      fun i hi => this i.val i.isLt hi
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      intro hm hmeven
      by_cases hm0 : m = 0
      · subst hm0; exact hstart (by omega)
      · by_contra hne
        have hmb : (t.1 ⟨m, hm⟩).val = b := (hab_mem ⟨m, hm⟩).resolve_left hne
        have hm1a : (t.1 ⟨m - 1, by omega⟩).val = a := by
          rcases hab_mem ⟨m - 1, by omega⟩ with h | h
          · exact h
          · exfalso
            have h0 := hnobb ⟨m - 1, by omega⟩ (by dsimp only; omega)
            have heq : (⟨(⟨m - 1, by omega⟩ : Fin n).val + 1, by dsimp only; omega⟩ : Fin n) =
                ⟨m, hm⟩ := Fin.ext (by dsimp only; omega)
            rw [heq] at h0; exact h0 ⟨h, hmb⟩
        have hexP : ∃ s, s ≤ m - 1 ∧
            ∀ r, s ≤ r → ∀ _hr2 : r ≤ m - 1, (t.1 ⟨r, by omega⟩).val = a :=
          ⟨m - 1, le_rfl, fun r hr1 hr2 => by
            have hreq : r = m - 1 := by omega
            subst hreq; exact hm1a⟩
        classical
        let s := Nat.find hexP
        have hs := Nat.find_spec hexP
        have hsleft : ∀ hs0 : 0 < s, (t.1 ⟨s - 1, by omega⟩).val ≠ a := fun hs0 hprev =>
          Nat.find_min hexP (by omega : s - 1 < s) ⟨by omega, fun r hr1 hr2 => by
            by_cases hrs : r = s - 1
            · subst hrs; exact hprev
            · exact hs.2 r (by omega) hr2⟩
        have hseven : s % 2 = 0 := by
          by_cases hs0 : s = 0
          · omega
          · by_contra hsodd
            exact hsleft (by omega) (ih (s - 1) (by omega) (by omega) (by omega))
        have hodd_len := hruns s (m - 1) hs.1 (by omega) hs.2 hsleft (fun hm1 => by
          have heq : (⟨m - 1 + 1, hm1⟩ : Fin n) = ⟨m, hm⟩ := Fin.ext (by dsimp only; omega)
          rw [heq]; exact hne)
        omega
  · rintro ⟨hab_mem, heven⟩
    refine ⟨hab_mem, fun h0 => heven ⟨0, h0⟩ (by simp),
      fun _ => heven ⟨n - 1, by omega⟩ (by dsimp only; omega), ?_, ?_⟩
    · intro i hi ⟨h1, h2⟩
      by_cases he : i.val % 2 = 0
      · have := heven i he; omega
      · have := heven ⟨i.val + 1, hi⟩ (by dsimp only; omega); omega
    · intro i j hij hj _ hsleft hsright
      have hi_even : i % 2 = 0 := by
        by_cases hi0 : i = 0
        · omega
        · by_contra hodd; exact hsleft (by omega) (heven ⟨i - 1, by omega⟩ (by dsimp only; omega))
      have hj_even : j % 2 = 0 := by
        by_cases hjn : j + 1 < n
        · by_contra hodd; exact hsright hjn (heven ⟨j + 1, hjn⟩ (by dsimp only; omega))
        · omega
      omega

/-! ### 2. Center Membership Criterion and Shared Helpers -/

/-- Center membership characterization for $\Pi_{n,k}$: a vertex lies in the center iff its
distance to every vertex is at most $\lfloor kn / 2 \rfloor$. -/
theorem mem_center_kPellGraph_iff {n k : ℕ} (hn : 1 ≤ n) (hk : 2 ≤ k)
    (t : KPellString n k) :
    t ∈ (kPellGraph n k).center ↔
      ∀ u : KPellString n k, (kPellGraph n k).dist t u ≤ k * n / 2 := by
  rw [SimpleGraph.mem_center_iff, radius_kPellGraph hn hk]
  constructor
  · intro hecc u
    have hle : (kPellGraph n k).edist t u ≤ ((k * n / 2 : ℕ) : ℕ∞) := by
      rw [← hecc]; exact SimpleGraph.edist_le_eccent
    rw [edist_kPellGraph_eq_kPellListDist hk, ← dist_kPellGraph_eq_kPellListDist hk] at hle
    exact_mod_cast hle
  · intro hall
    apply le_antisymm
    · rw [SimpleGraph.eccent_le_iff]
      intro u
      rw [edist_kPellGraph_eq_kPellListDist hk, ← dist_kPellGraph_eq_kPellListDist hk]
      exact_mod_cast hall u
    · rw [← radius_kPellGraph hn hk]
      exact SimpleGraph.radius_le_eccent

/-- A vertex of $\Pi_{n,k}$ having another vertex at distance strictly greater than
$\lfloor kn / 2 \rfloor$ does not belong to the center. -/
theorem not_mem_center_of_exists_dist_gt {n k : ℕ} (hn : 1 ≤ n) (hk : 2 ≤ k)
    {t : KPellString n k} (h : ∃ u : KPellString n k, k * n / 2 < (kPellGraph n k).dist t u) :
    t ∉ (kPellGraph n k).center := by
  rw [mem_center_kPellGraph_iff hn hk]; push Not; exact h

private theorem isKPellList_of_forall_lt {k : ℕ} {l : List (Fin (k + 1))}
    (hlt : ∀ x ∈ l, x.val < k) : IsKPellList k l := by
  induction l with
  | nil => simp
  | cons a t ih =>
    rw [isKPellList_cons_of_lt (hlt a List.mem_cons_self)]
    exact ih fun x hx => hlt x (List.mem_cons_of_mem _ hx)

private theorem not_mem_center_of_mem_k_even {n k : ℕ} (hn : 1 ≤ n) (hk : 2 ≤ k) (hke : Even k)
    {t : KPellString n k} (hkmem : ∃ i : Fin n, (t.1 i).val = k) :
    t ∉ (kPellGraph n k).center := by
  rcases hkmem with ⟨i, hi⟩
  have hpos := kkCount_pos_of_mem_k ((isKPellWord_iff t.1).mp t.2)
    (by rw [List.mem_ofFn]; exact ⟨i, Fin.ext hi⟩)
  obtain ⟨v, hv⟩ := exists_dist_ge_radius_even hk hke t
  have : 1 ≤ kkCount k (List.ofFn t.1) * (k - 1) := Nat.mul_pos hpos (by omega)
  exact not_mem_center_of_exists_dist_gt hn hk ⟨v, by omega⟩

private theorem list_split_at {α : Type*} (l : List α) {i : ℕ} (hi : i < l.length) :
    l = l.take i ++ l[i] :: l.drop (i + 1) := by
  have h1 := (List.take_append_drop i l).symm
  rwa [List.drop_eq_getElem_cons hi] at h1

private theorem list_split_pair {α : Type*} (l : List α) {i : ℕ} (hi : i + 1 < l.length) :
    l = l.take i ++ l[i] :: l[i + 1] :: l.drop (i + 2) := by
  have h1 := list_split_at l (i := i) (by omega)
  rwa [List.drop_eq_getElem_cons hi] at h1

/-! ### 3. Even $k$: $C(\Pi_{n,k}) = \Theta_n(k)$, Isomorphism with $\Gamma_n$, and Cardinality -/

private theorem kPellListDist_of_forall_lt_sum {n k : ℕ} (hk : 2 ≤ k)
    (u v : KPellString n k) (hu : ∀ i : Fin n, (u.1 i).val < k)
    (hv : ∀ i : Fin n, (v.1 i).val < k) :
    kPellListDist k (List.ofFn u.1) (List.ofFn v.1) =
      ∑ i : Fin n, (((u.1 i).val - (v.1 i).val) + ((v.1 i).val - (u.1 i).val)) := by
  induction n with
  | zero => simp
  | succ m ih =>
    let u' : KPellString m k := ⟨fun i => u.1 i.succ, (isKPellWord_iff _).mpr
      (isKPellList_of_forall_lt fun x hx => by
        rw [List.mem_ofFn] at hx; rcases hx with ⟨i, rfl⟩; exact hu i.succ)⟩
    let v' : KPellString m k := ⟨fun i => v.1 i.succ, (isKPellWord_iff _).mpr
      (isKPellList_of_forall_lt fun x hx => by
        rw [List.mem_ofFn] at hx; rcases hx with ⟨i, rfl⟩; exact hv i.succ)⟩
    rw [List.ofFn_succ, List.ofFn_succ, kPellListDist_cons_lt_cons_lt hk (hu 0) (hv 0),
      ih u' v' (fun i => hu i.succ) (fun i => hv i.succ), Fin.sum_univ_succ]

/-- **Theorem 4.2 (Even $k$, center set)** (`thm:center`, `main.tex:592`):
For $n \ge 2$ and even $k \ge 2$, $C(\Pi_{n,k}) = \Theta_n(k)$. -/
theorem center_kPellGraph_even {n k : ℕ} (hn : 2 ≤ n) (hk : 2 ≤ k) (hke : Even k) :
    (kPellGraph n k).center = thetaSet n k := by
  have h2k : 2 * (k / 2) = k := by rcases hke with ⟨r, rfl⟩; omega
  have hkn : n * (k / 2) = k * n / 2 := by
    rcases hke with ⟨r, rfl⟩
    have h1 : (r + r) * n = 2 * (n * r) := by ring
    have h2 : (r + r) * n / 2 = n * r := by rw [h1]; exact Nat.mul_div_right _ (by omega)
    have h3 : (r + r) / 2 = r := by omega
    rw [h2, h3]
  ext t
  constructor
  · intro ht
    by_contra hnot
    by_cases hkmem : ∃ i : Fin n, (t.1 i).val = k
    · exact not_mem_center_of_mem_k_even (by omega) hk hke hkmem ht
    · push Not at hkmem
      have hlt : ∀ i : Fin n, (t.1 i).val < k := fun i => by
        have := (t.1 i).isLt; have := hkmem i; omega
      by_cases hbad : ∃ i : Fin n, (t.1 i).val ≠ k / 2 - 1 ∧ (t.1 i).val ≠ k / 2
      · rcases hbad with ⟨i₀, hi1, hi2⟩
        let f : Fin n → Fin (k + 1) := fun j =>
          if j = i₀ then
            if (t.1 j).val < k / 2 then ⟨k - 1, by omega⟩ else ⟨0, by omega⟩
          else
            if _ : (t.1 j).val < k / 2 then ⟨(t.1 j).val + k / 2, by omega⟩
            else ⟨(t.1 j).val - k / 2, by omega⟩
        have hflt : ∀ j : Fin n, (f j).val < k := fun j => by
          have := hlt j; dsimp only [f]; split_ifs <;> dsimp only <;> omega
        let w : KPellString n k := ⟨f, (isKPellWord_iff f).mpr
          (isKPellList_of_forall_lt fun x hx => by
            rw [List.mem_ofFn] at hx; rcases hx with ⟨j, rfl⟩; exact hflt j)⟩
        have hdist : (kPellGraph n k).dist t w =
            ∑ j : Fin n, (((t.1 j).val - (w.1 j).val) + ((w.1 j).val - (t.1 j).val)) := by
          rw [dist_kPellGraph_eq_kPellListDist hk]
          exact kPellListDist_of_forall_lt_sum hk t w hlt hflt
        have hsum_ge : ∑ j : Fin n, (if j = i₀ then k / 2 + 1 else k / 2) ≤
            (kPellGraph n k).dist t w := by
          rw [hdist]
          apply Finset.sum_le_sum; intro j _
          have hj := hlt j; dsimp only [w, f]
          by_cases hji : j = i₀
          · subst hji; simp only [↓reduceIte]; split_ifs <;> dsimp only <;> omega
          · simp only [hji, ↓reduceIte]; split_ifs <;> dsimp only <;> omega
        have hsum_val : ∑ j : Fin n, (if j = i₀ then k / 2 + 1 else k / 2) =
            n * (k / 2) + 1 := by
          have hsplit : (fun j : Fin n => if j = i₀ then k / 2 + 1 else k / 2) =
              fun j => k / 2 + if j = i₀ then 1 else 0 := by funext j; split_ifs <;> omega
          rw [hsplit, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
            Fintype.card_fin, smul_eq_mul, Finset.sum_ite_eq']
          simp
        exact not_mem_center_of_exists_dist_gt (by omega) hk ⟨w, by omega⟩ ht
      · push Not at hbad
        have hall : ∀ i : Fin n, (t.1 i).val = k / 2 - 1 ∨ (t.1 i).val = k / 2 := fun i =>
          if h : (t.1 i).val = k / 2 - 1 then Or.inl h else Or.inr (hbad i h)
        have hpair : ∃ (i : Fin n) (hi : i.val + 1 < n),
            (t.1 i).val = k / 2 - 1 ∧ (t.1 ⟨i.val + 1, hi⟩).val = k / 2 - 1 := by
          rw [mem_thetaSet_iff] at hnot; push Not at hnot; exact hnot hall
        rcases hpair with ⟨i₀, hi₀, h0, h1⟩
        let l := List.ofFn t.1
        have hllen : l.length = n := List.length_ofFn
        have hsplit := list_split_pair l (i := i₀.val) (by omega)
        let pref := l.take i₀.val
        let suff := l.drop (i₀.val + 2)
        have hpref_p : IsKPellList k pref := isKPellList_of_forall_lt fun x hx => by
          have := List.mem_of_mem_take hx
          rw [List.mem_ofFn] at this; rcases this with ⟨j, rfl⟩; exact hlt j
        have hsuff_p : IsKPellList k suff := isKPellList_of_forall_lt fun x hx => by
          have := List.mem_of_mem_drop hx
          rw [List.mem_ofFn] at this; rcases this with ⟨j, rfl⟩; exact hlt j
        let wlist := evenRadiusWitness k hk pref ++
          [⟨k, Nat.lt_succ_self k⟩, ⟨k, Nat.lt_succ_self k⟩] ++
          evenRadiusWitness k hk suff
        have hwlen : wlist.length = n := by
          simp only [wlist, List.length_append, List.length_cons, List.length_nil,
            length_evenRadiusWitness hk hpref_p, length_evenRadiusWitness hk hsuff_p,
            pref, suff, List.length_take, List.length_drop, hllen]; omega
        have hwp : IsKPellList k wlist :=
          isKPellList_append
            (isKPellList_append (isKPellList_evenRadiusWitness hk hpref_p)
              ((isKPellList_cons_k_cons _ _).mpr ⟨rfl, by simp⟩))
            (isKPellList_evenRadiusWitness hk hsuff_p)
        let w := kPellStringOfList wlist hwlen hwp
        have hdist : (kPellGraph n k).dist t w =
            kPellListDist k pref (evenRadiusWitness k hk pref) +
            (2 * k - 1 - (k / 2 - 1) - (k / 2 - 1)) +
            kPellListDist k suff (evenRadiusWitness k hk suff) := by
          rw [dist_kPellGraph_eq_kPellListDist hk, ofFn_kPellStringOfList]
          change kPellListDist k l wlist = _
          rw [hsplit]
          have hli0 : (l[i₀.val]'(by omega)).val = k / 2 - 1 := by simp [l, h0]
          have hli1 : (l[i₀.val + 1]'(by omega)).val = k / 2 - 1 := by simp [l, h1]
          have h2p : IsKPellList k [l[i₀.val]'(by omega), l[i₀.val + 1]'(by omega)] :=
            isKPellList_of_forall_lt (by
              intro x hx
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
              rcases hx with rfl | rfl <;> omega)
          have hkkp : IsKPellList k [⟨k, Nat.lt_succ_self k⟩, ⟨k, Nat.lt_succ_self k⟩] :=
            (isKPellList_cons_k_cons _ _).mpr ⟨rfl, by simp⟩
          have hsplit' : pref ++ l[i₀.val]'(by omega) :: l[i₀.val + 1]'(by omega) :: suff =
              (pref ++ [l[i₀.val]'(by omega), l[i₀.val + 1]'(by omega)]) ++ suff := by
            simp [pref, suff]
          rw [hsplit', kPellListDist_append hk (isKPellList_append hpref_p h2p)
            (isKPellList_append (isKPellList_evenRadiusWitness hk hpref_p) hkkp)
            (by simp [length_evenRadiusWitness hk hpref_p]),
            kPellListDist_append hk hpref_p (isKPellList_evenRadiusWitness hk hpref_p)
            (length_evenRadiusWitness hk hpref_p).symm,
            kPellListDist_cons_lt_lt_cons_kk hk (by omega) (by omega), kPellListDist_nil,
            add_zero, hli0, hli1]
        rw [kPellListDist_evenRadiusWitness hk hke hpref_p,
          kPellListDist_evenRadiusWitness hk hke hsuff_p] at hdist
        have hlen_sum : pref.length + suff.length + 2 = n := by
          simp only [pref, suff, List.length_take, List.length_drop, hllen]; omega
        have hmul : pref.length * (k / 2) + suff.length * (k / 2) + 2 * (k / 2) = n * (k / 2) := by
          have : (pref.length + suff.length + 2) * (k / 2) = n * (k / 2) := by rw [hlen_sum]
          linarith
        exact not_mem_center_of_exists_dist_gt (by omega) hk ⟨w, by omega⟩ ht
  · intro ht
    rw [mem_thetaSet_iff] at ht
    rw [mem_center_kPellGraph_iff (by omega) hk]
    intro u
    rw [dist_kPellGraph_eq_kPellListDist hk]
    have hbd := kPellListDist_le_of_theta hk hke (t := List.ofFn t.1) (u := List.ofFn u.1)
      (by simp) ((isKPellWord_iff u.1).mp u.2)
      (fun x hx => by rw [List.mem_ofFn] at hx; rcases hx with ⟨i, rfl⟩; exact ht.1 i)
      (fun i hi => by
        rw [List.length_ofFn] at hi
        simpa [List.getElem_ofFn] using ht.2 ⟨i, by omega⟩ hi)
    rw [List.length_ofFn] at hbd; omega


end Papers.arxiv_2307_13317
