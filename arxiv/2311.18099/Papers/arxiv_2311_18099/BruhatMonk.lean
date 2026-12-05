module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zachary Hamaker, "Dual Schubert polynomials
   via a Cauchy identity", arXiv:2311.18099, https://arxiv.org/abs/2311.18099. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_18099.SchubertBasics

/-!
# Bruhat Covers, Bruhat Order, $k$-Bruhat Covers, and Monk's Rule

This module formalizes Bruhat covers, Bruhat order, $k$-Bruhat covers, edge weights, Monk's
multiplication rule (from `Combinatorics.DoubleSchubert.esymmPrefixPoly_one_mul_schubertPoly`),
and iterated Monk expansions for `arXiv:2311.18099` (*Dual Schubert polynomials via a Cauchy
identity*):

1. **Bruhat covers and Bruhat order**: `BruhatCover`, `BruhatLE`, antisymmetry, length
   monotonicity, transposition uniqueness `BruhatCover.unique_swap`, and support bounds
   `BruhatCover.lt_and_mem_symmSubgroup`.
2. **$k$-Bruhat covers**: `KBruhatCover`, finite enumeration `kBruhatCovers`, `kBruhatCovers_one`,
   and the bridge `kBruhatCovers_eq_image_monkPairs` to `Combinatorics.DoubleSchubert.monkPairs`.
3. **Polynomial edge weights**: `muEdge R u v = x_a - x_b` and its telescopic expansion
   `muEdge_eq_sum_Ico` as $\sum_{a \le d < b} (x_d - x_{d+1})$.
4. **Monk's rule and iterated Monk expansion**: `monk_formula`,
   `labeledChainCount`, length and subgroup bounds, finiteness `finite_support_labeledChainCount`,
   and `iterated_monk_formula`.

## Main declarations

* `BruhatCover`, `BruhatLE`, `KBruhatCover`, `kBruhatCovers`, `mem_kBruhatCovers_iff`,
  `kBruhatCovers_one`.
* `muEdge`, `muEdge_eq_X_sub_X`, `muEdge_eq_sum_Ico`.
* `monk_formula`, `labeledChainCount`, `finite_support_labeledChainCount`, `iterated_monk_formula`.

## Source correspondence

* `DualSchubNote.tex` (`arXiv:2311.18099`):
  * Section 2.1 (`BruhatCover`, `BruhatLE`, `KBruhatCover`)
  * Section 2.2
  * Section 2.3 (`\mu(u \to v) = X_a + \dots + X_{b-1}`)
  * Section 3
-/

public section

namespace Papers.arxiv_2311_18099

open Combinatorics.DoubleSchubert

section BruhatAndMonk

/-- A Bruhat cover $u \to v$ in $S_\infty$: $v = u (a, b)$ with $a < b$ and
$\ell(v) = \ell(u) + 1$. -/
def BruhatCover (u v : SymmInf) : Prop :=
  ∃ a b : ℕ, a < b ∧ v = u * swapPerm a b ∧ coxeterLength v = coxeterLength u + 1

/-- Definitional characterization of `BruhatCover`. -/
lemma bruhatCover_def (u v : SymmInf) :
    BruhatCover u v ↔
      ∃ a b : ℕ, a < b ∧ v = u * swapPerm a b ∧ coxeterLength v = coxeterLength u + 1 :=
  Iff.rfl

/-- Uniqueness of the transposition `(a, b)` in a Bruhat cover $u \to v$. -/
theorem BruhatCover.unique_swap {u : SymmInf} {a b a' b' : ℕ} (hab : a < b) (hab' : a' < b')
    (h : u * swapPerm a b = u * swapPerm a' b') : a = a' ∧ b = b' := by
  have hsw : swapPerm a b = swapPerm a' b' := mul_left_cancel h
  have heq : Equiv.swap a b = Equiv.swap a' b' := by
    simpa [coe_swapPerm] using congrArg (fun x : SymmInf ↦ (x : Equiv.Perm ℕ)) hsw
  by_cases haa' : a = a'
  · refine ⟨haa', ?_⟩
    subst haa'
    have hb := congrFun (congrArg DFunLike.coe heq) a
    simpa [Equiv.swap_apply_left] using hb
  · have ha_move : Equiv.swap a b a = b := Equiv.swap_apply_left a b
    rw [heq] at ha_move
    by_cases hab'' : a = b'
    · subst hab''
      rw [Equiv.swap_apply_right] at ha_move
      omega
    · rw [Equiv.swap_apply_of_ne_of_ne haa' hab''] at ha_move
      omega

/-- Every Bruhat cover increases Coxeter length by `1`. -/
theorem BruhatCover.length_eq {u v : SymmInf} (h : BruhatCover u v) :
    coxeterLength v = coxeterLength u + 1 := by
  obtain ⟨_, _, _, _, hlen⟩ := (bruhatCover_def u v).mp h
  exact hlen

/-- If $u \to v$ is a Bruhat cover and $v \in S_N$, then both endpoints of the cover
transposition are $< N$, and hence $u \in S_N$. -/
theorem BruhatCover.lt_and_mem_symmSubgroup {N : ℕ} {u v : SymmInf}
    (h : BruhatCover u v) (hv : v ∈ symmSubgroup N) :
    (∃ a b : ℕ, a < b ∧ b < N ∧ v = u * swapPerm a b) ∧ u ∈ symmSubgroup N := by
  obtain ⟨a, b, hab, rfl, hlen⟩ := (bruhatCover_def u v).mp h
  have hcov := (coxeterLength_mul_swapPerm_eq_add_one_iff hab u).mp hlen
  have hbN : b < N := by
    by_contra hnot
    have hNb : N ≤ b := Nat.le_of_not_lt hnot
    have hvb : ((u * swapPerm a b : SymmInf) : Equiv.Perm ℕ) b = b :=
      (mem_symmSubgroup_iff.mp hv) b hNb
    have hua : ((u * swapPerm a b : SymmInf) : Equiv.Perm ℕ) b = (u : Equiv.Perm ℕ) a := by
      simp [coe_swapPerm]
    have hub : ((u * swapPerm a b : SymmInf) : Equiv.Perm ℕ) a = (u : Equiv.Perm ℕ) b := by
      simp [coe_swapPerm]
    have hlt_ab : (u : Equiv.Perm ℕ) a < (u : Equiv.Perm ℕ) b := hcov.1
    rw [← hua, hvb] at hlt_ab
    by_cases haN : a < N
    · have hva : ((u * swapPerm a b : SymmInf) : Equiv.Perm ℕ) a < N :=
        apply_lt_of_mem_symmSubgroup hv haN
      rw [hub] at hva
      omega
    · have hva : ((u * swapPerm a b : SymmInf) : Equiv.Perm ℕ) a = a :=
        (mem_symmSubgroup_iff.mp hv) a (Nat.le_of_not_lt haN)
      rw [hub] at hva
      omega
  have huN : u ∈ symmSubgroup N := by
    have hsw : swapPerm a b ∈ symmSubgroup N := swapPerm_mem_symmSubgroup (by omega) hbN
    simpa [mul_assoc, swapPerm_mul_self] using mul_mem hv hsw
  exact ⟨⟨a, b, hab, hbN, rfl⟩, huN⟩

/-- The Bruhat order $u \le w$ on $S_\infty$ generated by the Bruhat cover relation. -/
def BruhatLE (u w : SymmInf) : Prop := Relation.ReflTransGen BruhatCover u w

/-- Definitional unfolding of `BruhatLE`. -/
lemma bruhatLE_def (u w : SymmInf) :
    BruhatLE u w ↔ Relation.ReflTransGen BruhatCover u w := Iff.rfl

/-- Reflexivity of Bruhat order. -/
theorem bruhatLE_refl (u : SymmInf) : BruhatLE u u := Relation.ReflTransGen.refl

/-- Transitivity of Bruhat order. -/
theorem bruhatLE_trans {u v w : SymmInf} (huv : BruhatLE u v) (hvw : BruhatLE v w) :
    BruhatLE u w := Relation.ReflTransGen.trans huv hvw

/-- Monotonicity of Coxeter length under Bruhat order. -/
theorem BruhatLE.length_le {u w : SymmInf} (h : BruhatLE u w) :
    coxeterLength u ≤ coxeterLength w := by
  induction h with
  | refl => exact le_rfl
  | tail _ hcov ih => have := hcov.length_eq; omega

/-- Antisymmetry of Bruhat order. -/
theorem bruhatLE_antisymm {u w : SymmInf} (huw : BruhatLE u w) (hwu : BruhatLE w u) :
    u = w := by
  induction huw using Relation.ReflTransGen.head_induction_on with
  | refl => rfl
  | head hcov hrest _ =>
    have h1 := hcov.length_eq
    have h2 := BruhatLE.length_le hrest
    have h3 := hwu.length_le
    omega

/-- Subgroup closure downward under Bruhat order. -/
theorem BruhatLE.mem_symmSubgroup {N : ℕ} {u w : SymmInf} (h : BruhatLE u w)
    (hw : w ∈ symmSubgroup N) : u ∈ symmSubgroup N := by
  induction h with
  | refl => exact hw
  | tail _ hcov ih => exact ih (hcov.lt_and_mem_symmSubgroup hw).2

/-- A $k$-Bruhat cover $u \xrightarrow{k} v$ (in $0$-indexed convention): $v = u (a, b)$ with
$a \le k < b$ and $\ell(v) = \ell(u) + 1$. -/
def KBruhatCover (k : ℕ) (u v : SymmInf) : Prop :=
  ∃ a b : ℕ, a ≤ k ∧ k < b ∧ v = u * swapPerm a b ∧ coxeterLength v = coxeterLength u + 1

/-- Definitional characterization of `KBruhatCover`. -/
lemma kBruhatCover_def (k : ℕ) (u v : SymmInf) :
    KBruhatCover k u v ↔
      ∃ a b : ℕ, a ≤ k ∧ k < b ∧ v = u * swapPerm a b ∧ coxeterLength v = coxeterLength u + 1 :=
  Iff.rfl

/-- Every $k$-Bruhat cover is in particular a Bruhat cover. -/
theorem KBruhatCover.bruhatCover {k : ℕ} {u v : SymmInf} (h : KBruhatCover k u v) :
    BruhatCover u v := by
  obtain ⟨a, b, hak, hkb, rfl, hlen⟩ := (kBruhatCover_def k u v).mp h
  exact ⟨a, b, by omega, rfl, hlen⟩

/-- Deciding $k$-Bruhat cover status from a Bruhat cover transposition. -/
theorem kBruhatCover_iff_of_bruhatCover {k a b : ℕ} {u : SymmInf} (hab : a < b)
    (hlen : coxeterLength (u * swapPerm a b) = coxeterLength u + 1) :
    KBruhatCover k u (u * swapPerm a b) ↔ a ≤ k ∧ k < b := by
  refine ⟨fun h ↦ ?_, fun ⟨hak, hkb⟩ ↦ ⟨a, b, hak, hkb, rfl, hlen⟩⟩
  obtain ⟨a', b', ha', hb', heq, _⟩ := (kBruhatCover_def k u _).mp h
  obtain ⟨rfl, rfl⟩ := BruhatCover.unique_swap hab (by omega) heq
  exact ⟨ha', hb'⟩

/-- The finite set of $k$-Bruhat covers of $u \in S_\infty$. -/
noncomputable def kBruhatCovers (k : ℕ) (u : SymmInf) : Finset SymmInf := by
  classical
  exact ((Finset.range (k + 1)).biUnion fun i ↦
    ((chevalleyCovers u i).filter (k < ·)).image fun q ↦ u * swapPerm i q)

@[simp] theorem mem_kBruhatCovers_iff {k : ℕ} {u w : SymmInf} :
    w ∈ kBruhatCovers k u ↔ KBruhatCover k u w := by
  classical
  simp only [kBruhatCovers, Finset.mem_biUnion, Finset.mem_range, Finset.mem_image,
    Finset.mem_filter, mem_chevalleyCovers_iff]
  constructor
  · rintro ⟨i, hi, q, ⟨⟨_, hlen⟩, hkq⟩, rfl⟩
    exact ⟨i, q, by omega, hkq, rfl, hlen⟩
  · rintro ⟨a, b, hak, hkb, rfl, hlen⟩
    exact ⟨a, by omega, b, ⟨⟨by omega, hlen⟩, hkb⟩, rfl⟩

/-- The unique $k$-Bruhat cover of `1` is the simple reflection `simpleReflection k`. -/
theorem kBruhatCovers_one (k : ℕ) :
    kBruhatCovers k 1 = {simpleReflection k} := by
  ext w
  rw [mem_kBruhatCovers_iff, Finset.mem_singleton]
  constructor
  · rintro ⟨a, b, hak, hkb, rfl, hlen⟩
    rw [one_mul] at hlen ⊢
    have hab : a < b := by omega
    have hcov := (coxeterLength_mul_swapPerm_eq_add_one_iff hab 1).mp (by simpa using hlen)
    have hba : b = a + 1 := by
      by_contra hne
      exact hcov.2 (a + 1) (by omega) (by omega) (by simp; omega)
    have hak' : a = k := by omega
    subst hak'
    rw [hba, simpleReflection_def]
  · rintro rfl
    exact ⟨k, k + 1, le_rfl, Nat.lt_succ_self k, by simp [simpleReflection_def],
      by simp [coxeterLength_simpleReflection]⟩

/-- The polynomial edge weight $\mu(u \to v) = x_a - x_b$ of a Bruhat cover $v = u (a, b)$
($a < b$), guarded to $0$ when $u \to v$ does not hold. -/
noncomputable def muEdge (R : Type*) [CommRing R] (u v : SymmInf) : MvPolynomial ℕ R :=
  @dite (MvPolynomial ℕ R) (BruhatCover u v) (Classical.propDecidable _)
    (fun h ↦ MvPolynomial.X ((bruhatCover_def u v).mp h).choose -
      MvPolynomial.X ((bruhatCover_def u v).mp h).choose_spec.choose)
    (fun _ ↦ 0)

/-- Definitional unfolding of `muEdge`. -/
lemma muEdge_def (R : Type*) [CommRing R] (u v : SymmInf) :
    muEdge R u v =
      @dite (MvPolynomial ℕ R) (BruhatCover u v) (Classical.propDecidable _)
        (fun h ↦ MvPolynomial.X ((bruhatCover_def u v).mp h).choose -
          MvPolynomial.X ((bruhatCover_def u v).mp h).choose_spec.choose)
        (fun _ ↦ 0) :=
  (rfl)

/-- Explicit formula for `muEdge` when $v = u (a, b)$ with $a < b$ and
$\ell(v) = \ell(u) + 1$. -/
theorem muEdge_eq_X_sub_X {R : Type*} [CommRing R] {u : SymmInf} {a b : ℕ} (hab : a < b)
    (hlen : coxeterLength (u * swapPerm a b) = coxeterLength u + 1) :
    muEdge R u (u * swapPerm a b) = MvPolynomial.X a - MvPolynomial.X b := by
  have hcov : BruhatCover u (u * swapPerm a b) := ⟨a, b, hab, rfl, hlen⟩
  rw [muEdge_def]
  split_ifs
  have hspec := ((bruhatCover_def u (u * swapPerm a b)).mp hcov).choose_spec.choose_spec
  obtain ⟨ha, hb⟩ := BruhatCover.unique_swap hspec.1 hab hspec.2.1.symm
  rw [hb, ha]

private lemma X_sub_X_eq_sum_Ico {R : Type*} [CommRing R] {a b : ℕ} (hab : a ≤ b) :
    (MvPolynomial.X a - MvPolynomial.X b : MvPolynomial ℕ R) =
      ∑ d ∈ Finset.Ico a b, (MvPolynomial.X d - MvPolynomial.X (d + 1)) := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ m hm ih =>
    rw [Finset.sum_Ico_succ_top hm, ← ih]
    ring

/-- Expansion $\mu(u \to v) = \sum_{a \le d < b} (x_d - x_{d+1}) = \sum_{u \xrightarrow{d} v} X_d$
for a Bruhat cover. -/
theorem muEdge_eq_sum_Ico {R : Type*} [CommRing R] {u : SymmInf} {a b : ℕ} (hab : a < b)
    (hlen : coxeterLength (u * swapPerm a b) = coxeterLength u + 1) :
    muEdge R u (u * swapPerm a b) =
      ∑ d ∈ Finset.Ico a b, (MvPolynomial.X d - MvPolynomial.X (d + 1)) := by
  rw [muEdge_eq_X_sub_X hab hlen, X_sub_X_eq_sum_Ico hab.le]

/-- **Monk's rule**: for $v \in S_\infty$ and $k \in \mathbb{N}_0$,
$\mathfrak{S}_{s_k} \cdot \mathfrak{S}_v = \sum_{v \xrightarrow{k} w} \mathfrak{S}_w$,
derived from `Combinatorics.DoubleSchubert.esymmPrefixPoly_one_mul_schubertPoly`. -/
theorem monk_formula (R : Type*) [CommRing R] (v : SymmInf) (k : ℕ) :
    schubertPoly R (simpleReflection k) * schubertPoly R v =
      ∑ w ∈ kBruhatCovers k v, schubertPoly R w := by
  rw [schubertPoly_simpleReflection, ← esymmPrefixPoly_one_right (R := R) (k + 1),
    esymmPrefixPoly_one_mul_schubertPoly]
  refine Finset.sum_bij (fun p _ ↦ v * swapPerm p.1 p.2) (fun p hp ↦ ?_)
    (fun p₁ hp₁ p₂ hp₂ heq ↦ ?_) (fun w hw ↦ ?_) (fun _ _ ↦ rfl)
  · rw [mem_monkPairs_iff] at hp
    exact mem_kBruhatCovers_iff.mpr ⟨p.1, p.2, by omega, by omega, rfl, hp.2.2⟩
  · rw [mem_monkPairs_iff] at hp₁ hp₂
    have h := BruhatCover.unique_swap (by omega : p₁.1 < p₁.2) (by omega : p₂.1 < p₂.2) heq
    exact Prod.ext h.1 h.2
  · obtain ⟨a, b, hak, hkb, rfl, hlen⟩ := mem_kBruhatCovers_iff.mp hw
    exact ⟨(a, b), mem_monkPairs_iff.mpr ⟨by omega, by omega, hlen⟩, rfl⟩

/-- Count $|\mathcal{C}_{\mathbf{d}}(u, w)|$ of labeled Bruhat chains from `u` to `w`
with label sequence `d`. -/
noncomputable def labeledChainCount : List ℕ → SymmInf → SymmInf → ℕ
  | [], u, w =>
    @ite ℕ (u = w) (Classical.propDecidable _) 1 0
  | d :: ds, u, w => ∑ v ∈ kBruhatCovers d u, labeledChainCount ds v w

@[simp] theorem labeledChainCount_nil (u w : SymmInf) [Decidable (u = w)] :
    labeledChainCount [] u w = if u = w then 1 else 0 := by
  classical
  by_cases h : u = w <;> simp [labeledChainCount, h]

/-- Cons-recurrence for `labeledChainCount`. -/
theorem labeledChainCount_cons (d : ℕ) (ds : List ℕ) (u w : SymmInf) :
    labeledChainCount (d :: ds) u w =
      ∑ v ∈ kBruhatCovers d u, labeledChainCount ds v w :=
  (rfl)

/-- If `labeledChainCount d u w ≠ 0`, then $\ell(w) = \ell(u) + |d|$. -/
theorem coxeterLength_eq_of_labeledChainCount_ne_zero :
    ∀ {d : List ℕ} {u w : SymmInf},
      labeledChainCount d u w ≠ 0 → coxeterLength w = coxeterLength u + d.length := by
  intro d
  induction d with
  | nil =>
    intro u w h
    classical
    rw [labeledChainCount_nil] at h
    split_ifs at h with heq
    · subst heq; simp
    · exact absurd rfl h
  | cons a ds ih =>
    intro u w h
    rw [labeledChainCount_cons] at h
    obtain ⟨v, hv, hvne⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    have hcov := (mem_kBruhatCovers_iff.mp hv).bruhatCover.length_eq
    have hih := ih hvne
    simp only [List.length_cons]
    omega

/-- Bound on terminal permutations in a labeled chain from `u`:
if `labeledChainCount d u w ≠ 0`, `u ∈ symmSubgroup N`, and `∀ r ∈ d, r < N`, then
`w ∈ symmSubgroup (N + d.length)`. -/
theorem mem_symmSubgroup_of_labeledChainCount_ne_zero :
    ∀ {d : List ℕ} {N : ℕ} {u w : SymmInf},
      u ∈ symmSubgroup N → (∀ r ∈ d, r < N) → labeledChainCount d u w ≠ 0 →
      w ∈ symmSubgroup (N + d.length) := by
  intro d
  induction d with
  | nil =>
    intro N u w hu _ h
    classical
    rw [labeledChainCount_nil] at h
    split_ifs at h with heq
    · subst heq; simpa using hu
    · exact absurd rfl h
  | cons k ds ih =>
    intro N u w hu hd h
    rw [labeledChainCount_cons] at h
    obtain ⟨v, hv, hvne⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    obtain ⟨a, b, hak, hkb, rfl, hlen⟩ := (kBruhatCover_def k u v).mp (mem_kBruhatCovers_iff.mp hv)
    have hkN : k < N := hd k (List.mem_cons_self ..)
    have hcov := (coxeterLength_mul_swapPerm_eq_add_one_iff (by omega : a < b) u).mp hlen
    have hb_le : b ≤ N := by
      by_contra hnot
      have hNb : N < b := Nat.lt_of_not_ge hnot
      have hNa : a < N := by omega
      have huN : (u : Equiv.Perm ℕ) N = N := (mem_symmSubgroup_iff.mp hu) N le_rfl
      have hua : (u : Equiv.Perm ℕ) a < N := apply_lt_of_mem_symmSubgroup hu hNa
      have hub : (u : Equiv.Perm ℕ) b = b := (mem_symmSubgroup_iff.mp hu) b hNb.le
      exact hcov.2 N hNa hNb ⟨by omega, by omega⟩
    have hv_mem : u * swapPerm a b ∈ symmSubgroup (N + 1) :=
      mul_mem (symmSubgroup_mono (Nat.le_succ N) hu)
        (swapPerm_mem_symmSubgroup (by omega) (by omega))
    have hds : ∀ r ∈ ds, r < N + 1 :=
      fun r hr ↦ Nat.lt_succ_of_lt (hd r (List.mem_cons_of_mem _ hr))
    simpa [List.length_cons, Nat.add_assoc, Nat.add_comm 1 ds.length] using ih hv_mem hds hvne

/-- Support finiteness for `labeledChainCount d u`: only finitely many `w` satisfy
`labeledChainCount d u w ≠ 0`. -/
theorem finite_support_labeledChainCount (d : List ℕ) (u : SymmInf) :
    {w : SymmInf | labeledChainCount d u w ≠ 0}.Finite := by
  induction d generalizing u with
  | nil =>
    classical
    refine Set.Finite.subset (Set.finite_singleton u) fun w hw ↦ ?_
    change labeledChainCount [] u w ≠ 0 at hw
    rw [labeledChainCount_nil] at hw
    split_ifs at hw with h
    · exact h.symm
    · exact absurd rfl hw
  | cons a ds ih =>
    refine ((kBruhatCovers a u).finite_toSet.biUnion fun v _ ↦ ih v).subset fun w hw ↦ ?_
    change labeledChainCount (a :: ds) u w ≠ 0 at hw
    rw [labeledChainCount_cons] at hw
    obtain ⟨v, hv, hvne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hw
    exact Set.mem_iUnion₂.mpr ⟨v, Finset.mem_coe.mpr hv, hvne⟩

/-- **Iterated Monk's formula**:
$(\mathfrak{S}_{s_{d_p}} \cdots \mathfrak{S}_{s_{d_1}}) \cdot \mathfrak{S}_u =
\sum_w |\mathcal{C}_{\mathbf{d}}(u, w)| \, \mathfrak{S}_w$. -/
theorem iterated_monk_formula (R : Type*) [CommRing R] (d : List ℕ) (u : SymmInf) :
    (d.map fun r ↦ schubertPoly R (simpleReflection r)).prod * schubertPoly R u =
      ∑ w ∈ (finite_support_labeledChainCount d u).toFinset,
        (labeledChainCount d u w : MvPolynomial ℕ R) * schubertPoly R w := by
  classical
  induction d generalizing u with
  | nil =>
    simp only [List.map_nil, List.prod_nil, one_mul]
    have hsupp : (finite_support_labeledChainCount [] u).toFinset = {u} := by
      ext w
      simp [eq_comm]
    rw [hsupp, Finset.sum_singleton, labeledChainCount_nil]
    simp
  | cons a ds ih =>
    simp only [List.map_cons, List.prod_cons]
    have hassoc : (schubertPoly R (simpleReflection a) *
        (ds.map fun r ↦ schubertPoly R (simpleReflection r)).prod) * schubertPoly R u =
        (ds.map fun r ↦ schubertPoly R (simpleReflection r)).prod *
          (schubertPoly R (simpleReflection a) * schubertPoly R u) := by ring
    rw [hassoc, monk_formula, Finset.mul_sum]
    simp_rw [ih]
    have hexpand : (∑ v ∈ kBruhatCovers a u,
        ∑ w ∈ (finite_support_labeledChainCount ds v).toFinset,
          (labeledChainCount ds v w : MvPolynomial ℕ R) * schubertPoly R w) =
        ∑ w ∈ (finite_support_labeledChainCount (a :: ds) u).toFinset,
          ∑ v ∈ kBruhatCovers a u,
            (labeledChainCount ds v w : MvPolynomial ℕ R) * schubertPoly R w := by
      have heq_v : ∀ v ∈ kBruhatCovers a u,
          (∑ w ∈ (finite_support_labeledChainCount ds v).toFinset,
            (labeledChainCount ds v w : MvPolynomial ℕ R) * schubertPoly R w) =
          ∑ w ∈ (finite_support_labeledChainCount (a :: ds) u).toFinset,
            (labeledChainCount ds v w : MvPolynomial ℕ R) * schubertPoly R w := fun v hv ↦ by
        refine Finset.sum_subset (fun w hw ↦ ?_) (fun w _ hnot ↦ ?_)
        · rw [Set.Finite.mem_toFinset] at hw ⊢
          change labeledChainCount (a :: ds) u w ≠ 0
          rw [labeledChainCount_cons]
          exact ne_of_gt (Finset.sum_pos' (fun _ _ ↦ Nat.zero_le _)
            ⟨v, hv, Nat.pos_of_ne_zero hw⟩)
        · rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, not_not] at hnot
          simp [hnot]
      rw [Finset.sum_congr rfl heq_v, Finset.sum_comm]
    rw [hexpand]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    rw [labeledChainCount_cons, Nat.cast_sum, Finset.sum_mul]

end BruhatAndMonk

end Papers.arxiv_2311_18099
