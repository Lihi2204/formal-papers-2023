module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Melvyn B. Nathanson, "Permutation Patterns
   of the Iterated Syracuse Function", arXiv:2308.00644, https://arxiv.org/abs/2308.00644v1.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2308_00644.PairsAndNonFive
public import Papers.arxiv_2308_00644.CongruenceFiveLemmas

/-!
# Syracuse Triple Patterns for $m \equiv 5 \pmod 8$ and Full Length-3 Theorem

Formalizes Section 4 and Section 1 of Melvyn B. Nathanson, *Permutation Patterns of the Iterated
Syracuse Function* (`arXiv:2308.00644`, Integers 24A (2024), #A14, pp. 1–24).

Every declaration lives inside `namespace Papers.arxiv_2308_00644` and is proved under standard
Lean axioms.

## Main declarations

- `fiveClassA`, `fiveClassB`, `fiveClassC`, `fiveClassD`, `fiveTail`, `fiveTail_eq_union`.
- `mod_eight_eq_five_pattern_or_r0Set`, `exists_subset_hasRelativeDensity_of_le`.
- `approx321`, `approx312`, `theorem_triples_five`.
- `syracusePatternSet_perm123_eq`, `syracusePatternSet_perm213_eq`,
  `syracusePatternSet_perm132_eq`, `syracusePatternSet_perm231_eq`,
  `syracusePatternSet_perm312_subset_mod_eight_five`, `syracusePatternSet_perm321_eq_union`,
  `theorem_triples`.

## Source correspondence

- `main.tex` Section 4 and
  Section 1.

## Formalization Notes

None.
-/

public section

open Filter
open scoped Topology symmDiff

namespace Papers.arxiv_2308_00644

/-! ### 1. Congruence-Class Decompositions for $m \equiv 5 \pmod 8$ -/

/-- Level-`k` congruence class `r_k + 2 * 4^k (mod 2 * 4^(k + 1))` (pattern `(3, 2, 1)`). -/
def fiveClassA (k : ℕ) : Set ℕ := {m : ℕ | m ≡ rSeq k + 2 * 4 ^ k [MOD 2 * 4 ^ (k + 1)]}
/-- Definitional unfolding of `fiveClassA`. -/
lemma fiveClassA_def (k : ℕ) :
    fiveClassA k = {m : ℕ | m ≡ rSeq k + 2 * 4 ^ k [MOD 2 * 4 ^ (k + 1)]} := by rfl
/-- Membership characterization for `fiveClassA`. -/
@[simp] theorem mem_fiveClassA (k m : ℕ) :
    m ∈ fiveClassA k ↔ m ≡ rSeq k + 2 * 4 ^ k [MOD 2 * 4 ^ (k + 1)] := by rfl

/-- Level-`k` congruence class `r_k (mod 4^(k + 2))` (`perm321` off `rSeq k`). -/
def fiveClassB (k : ℕ) : Set ℕ := {m : ℕ | m ≡ rSeq k [MOD 4 ^ (k + 2)]}
/-- Definitional unfolding of `fiveClassB`. -/
lemma fiveClassB_def (k : ℕ) : fiveClassB k = {m : ℕ | m ≡ rSeq k [MOD 4 ^ (k + 2)]} := by rfl
/-- Membership characterization for `fiveClassB`. -/
@[simp] theorem mem_fiveClassB (k m : ℕ) :
    m ∈ fiveClassB k ↔ m ≡ rSeq k [MOD 4 ^ (k + 2)] := by rfl

/-- Level-`k` congruence class `r_{k + 1} + 2 * 4^k (mod 2 * 4^(k + 1))` (pattern `(3, 1, 2)`). -/
def fiveClassC (k : ℕ) : Set ℕ := {m : ℕ | m ≡ rSeq (k + 1) + 2 * 4 ^ k [MOD 2 * 4 ^ (k + 1)]}
/-- Definitional unfolding of `fiveClassC`. -/
lemma fiveClassC_def (k : ℕ) :
    fiveClassC k = {m : ℕ | m ≡ rSeq (k + 1) + 2 * 4 ^ k [MOD 2 * 4 ^ (k + 1)]} := by rfl
/-- Membership characterization for `fiveClassC`. -/
@[simp] theorem mem_fiveClassC (k m : ℕ) :
    m ∈ fiveClassC k ↔ m ≡ rSeq (k + 1) + 2 * 4 ^ k [MOD 2 * 4 ^ (k + 1)] := by rfl

/-- Level-`k` congruence class `r_{k + 1} + 4^(k + 1) (mod 4^(k + 2))` (pattern `(3, 1, 2)`). -/
def fiveClassD (k : ℕ) : Set ℕ := {m : ℕ | m ≡ rSeq (k + 1) + 4 ^ (k + 1) [MOD 4 ^ (k + 2)]}
/-- Definitional unfolding of `fiveClassD`. -/
lemma fiveClassD_def (k : ℕ) :
    fiveClassD k = {m : ℕ | m ≡ rSeq (k + 1) + 4 ^ (k + 1) [MOD 4 ^ (k + 2)]} := by rfl
/-- Membership characterization for `fiveClassD`. -/
@[simp] theorem mem_fiveClassD (k m : ℕ) :
    m ∈ fiveClassD k ↔ m ≡ rSeq (k + 1) + 4 ^ (k + 1) [MOD 4 ^ (k + 2)] := by rfl

/-- Level-`k` tail congruence class `r_k (mod 2 * 4^k)`. -/
def fiveTail (k : ℕ) : Set ℕ := {m : ℕ | m ≡ rSeq k [MOD 2 * 4 ^ k]}
/-- Definitional unfolding of `fiveTail`. -/
lemma fiveTail_def (k : ℕ) : fiveTail k = {m : ℕ | m ≡ rSeq k [MOD 2 * 4 ^ k]} := by rfl
/-- Membership characterization for `fiveTail`. -/
@[simp] theorem mem_fiveTail (k m : ℕ) : m ∈ fiveTail k ↔ m ≡ rSeq k [MOD 2 * 4 ^ k] := by rfl

/-- At `k = 1`, `fiveTail 1` is the residue class `5 (mod 8)`. -/
theorem fiveTail_one : fiveTail 1 = {m : ℕ | m % 8 = 5} := by
  ext m; simp [Nat.ModEq]

private lemma rSeq_lt_two_mul_pow_four (k : ℕ) : rSeq k < 2 * 4 ^ k := by
  have hr := three_mul_rSeq_add_one k
  have h4 : 4 ^ (k + 1) = 4 * 4 ^ k := by ring
  omega

private lemma add_mul_modEq_mul_iff {a c d t u : ℕ} (hac : a < c) (hd : 0 < d) (hu : u < d) :
    a + c * t ≡ a + c * u [MOD c * d] ↔ t % d = u := by
  rw [Nat.ModEq]
  have hdiv : t = d * (t / d) + t % d := (Nat.div_add_mod t d).symm
  have hlt_u : t % d < d := Nat.mod_lt t hd
  have hlt1 : a + c * (t % d) < c * d := by nlinarith
  have hlt2 : a + c * u < c * d := by nlinarith
  have hrew : a + c * t = a + c * (t % d) + c * d * (t / d) := by
    conv_lhs => rw [hdiv]
    ring
  rw [hrew, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2]
  exact ⟨fun h ↦ Nat.mul_left_cancel (by omega : 0 < c) (by omega), fun h ↦ by rw [h]⟩

private lemma fiveTail_eq_exists_mul {k m : ℕ} :
    m ∈ fiveTail k ↔ ∃ t : ℕ, m = rSeq k + 2 * 4 ^ k * t := by
  have hr := rSeq_lt_two_mul_pow_four k
  rw [mem_fiveTail, Nat.ModEq, Nat.mod_eq_of_lt hr]
  refine ⟨fun h ↦ ⟨m / (2 * 4 ^ k), by have hd := Nat.div_add_mod m (2 * 4 ^ k); omega⟩, ?_⟩
  rintro ⟨t, rfl⟩
  rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr]

private lemma fiveTail_of_modEq_add_mul {k m u M : ℕ}
    (h : m ≡ rSeq k + 2 * 4 ^ k * u [MOD M]) (hdvd : 2 * 4 ^ k ∣ M) : m ∈ fiveTail k := by
  rw [mem_fiveTail]
  have hm := h.of_dvd hdvd
  rwa [Nat.ModEq, Nat.add_mul_mod_self_left] at hm

private lemma mem_fiveClassA_of_fiveTail {k t : ℕ} :
    rSeq k + 2 * 4 ^ k * t ∈ fiveClassA k ↔ t % 4 = 1 := by
  rw [mem_fiveClassA, show 2 * 4 ^ (k + 1) = (2 * 4 ^ k) * 4 by ring,
    show rSeq k + 2 * 4 ^ k = rSeq k + (2 * 4 ^ k) * 1 by ring]
  exact add_mul_modEq_mul_iff (rSeq_lt_two_mul_pow_four k) (by decide) (by decide)

private lemma mem_fiveClassB_of_fiveTail {k t : ℕ} :
    rSeq k + 2 * 4 ^ k * t ∈ fiveClassB k ↔ t % 8 = 0 := by
  rw [mem_fiveClassB, show 4 ^ (k + 2) = (2 * 4 ^ k) * 8 by ring]
  conv_lhs => rw [show rSeq k = rSeq k + (2 * 4 ^ k) * 0 by ring]
  exact add_mul_modEq_mul_iff (rSeq_lt_two_mul_pow_four k) (by decide) (by decide)

private lemma mem_fiveClassC_of_fiveTail {k t : ℕ} :
    rSeq k + 2 * 4 ^ k * t ∈ fiveClassC k ↔ t % 4 = 3 := by
  rw [mem_fiveClassC, rSeq_succ, show 2 * 4 ^ (k + 1) = (2 * 4 ^ k) * 4 by ring,
    show rSeq k + 4 ^ (k + 1) + 2 * 4 ^ k = rSeq k + (2 * 4 ^ k) * 3 by ring]
  exact add_mul_modEq_mul_iff (rSeq_lt_two_mul_pow_four k) (by decide) (by decide)

private lemma mem_fiveClassD_of_fiveTail {k t : ℕ} :
    rSeq k + 2 * 4 ^ k * t ∈ fiveClassD k ↔ t % 8 = 4 := by
  rw [mem_fiveClassD, rSeq_succ, show 4 ^ (k + 2) = (2 * 4 ^ k) * 8 by ring,
    show rSeq k + 4 ^ (k + 1) + 4 ^ (k + 1) = rSeq k + (2 * 4 ^ k) * 4 by ring]
  exact add_mul_modEq_mul_iff (rSeq_lt_two_mul_pow_four k) (by decide) (by decide)

private lemma mem_fiveTail_succ_of_fiveTail {k t : ℕ} :
    rSeq k + 2 * 4 ^ k * t ∈ fiveTail (k + 1) ↔ t % 4 = 2 := by
  rw [mem_fiveTail, rSeq_succ, show 2 * 4 ^ (k + 1) = (2 * 4 ^ k) * 4 by ring,
    show rSeq k + 4 ^ (k + 1) = rSeq k + (2 * 4 ^ k) * 2 by ring]
  exact add_mul_modEq_mul_iff (rSeq_lt_two_mul_pow_four k) (by decide) (by decide)

private def fivePart (k : ℕ) (i : Fin 5) : Set ℕ :=
  match i with
  | 0 => fiveClassA k | 1 => fiveClassB k | 2 => fiveClassC k
  | 3 => fiveClassD k | 4 => fiveTail (k + 1)

private lemma fivePart_subset_fiveTail (k : ℕ) (i : Fin 5) : fivePart k i ⊆ fiveTail k := by
  intro m hm
  rcases i with ⟨v, hv⟩
  rcases (by omega : v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3 ∨ v = 4) with rfl | rfl | rfl | rfl | rfl
  · change m ∈ fiveClassA k at hm
    exact fiveTail_of_modEq_add_mul (u := 1) (by rw [mem_fiveClassA] at hm; rwa [mul_one])
      ⟨4, by ring⟩
  · change m ∈ fiveClassB k at hm
    exact fiveTail_of_modEq_add_mul (u := 0)
      (by rw [mem_fiveClassB] at hm; rwa [mul_zero, add_zero]) ⟨8, by ring⟩
  · change m ∈ fiveClassC k at hm
    have h : m ≡ rSeq k + 2 * 4 ^ k * 3 [MOD 2 * 4 ^ (k + 1)] := by
      rw [mem_fiveClassC, rSeq_succ] at hm
      rwa [show rSeq k + 2 * 4 ^ k * 3 = rSeq k + 4 ^ (k + 1) + 2 * 4 ^ k by ring]
    exact fiveTail_of_modEq_add_mul h ⟨4, by ring⟩
  · change m ∈ fiveClassD k at hm
    have h : m ≡ rSeq k + 2 * 4 ^ k * 4 [MOD 4 ^ (k + 2)] := by
      rw [mem_fiveClassD, rSeq_succ] at hm
      rwa [show rSeq k + 2 * 4 ^ k * 4 = rSeq k + 4 ^ (k + 1) + 4 ^ (k + 1) by ring]
    exact fiveTail_of_modEq_add_mul h ⟨8, by ring⟩
  · change m ∈ fiveTail (k + 1) at hm
    have h : m ≡ rSeq k + 2 * 4 ^ k * 2 [MOD 2 * 4 ^ (k + 1)] := by
      rw [mem_fiveTail, rSeq_succ] at hm
      rwa [show rSeq k + 2 * 4 ^ k * 2 = rSeq k + 4 ^ (k + 1) by ring]
    exact fiveTail_of_modEq_add_mul h ⟨4, by ring⟩

private lemma fiveTail_le_subset_fiveTail {k l : ℕ} (hkl : k ≤ l) : fiveTail l ⊆ fiveTail k := by
  induction l with
  | zero =>
    have hk : k = 0 := by omega
    subst hk
    exact Set.Subset.rfl
  | succ l ih =>
    rcases Nat.eq_or_lt_of_le hkl with rfl | hlt
    · exact Set.Subset.rfl
    · exact (fivePart_subset_fiveTail l 4).trans (ih (by omega))

private lemma mem_fivePart_of_fiveTail {k t : ℕ} {i : Fin 5} :
    rSeq k + 2 * 4 ^ k * t ∈ fivePart k i ↔
      (i.1 = 0 ∧ t % 4 = 1) ∨ (i.1 = 1 ∧ t % 8 = 0) ∨ (i.1 = 2 ∧ t % 4 = 3) ∨
        (i.1 = 3 ∧ t % 8 = 4) ∨ (i.1 = 4 ∧ t % 4 = 2) := by
  rcases i with ⟨v, hv⟩
  rcases (by omega : v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3 ∨ v = 4) with rfl | rfl | rfl | rfl | rfl
  · change _ ∈ fiveClassA k ↔ _; rw [mem_fiveClassA_of_fiveTail]; simp
  · change _ ∈ fiveClassB k ↔ _; rw [mem_fiveClassB_of_fiveTail]; simp
  · change _ ∈ fiveClassC k ↔ _; rw [mem_fiveClassC_of_fiveTail]; simp
  · change _ ∈ fiveClassD k ↔ _; rw [mem_fiveClassD_of_fiveTail]; simp
  · change _ ∈ fiveTail (k + 1) ↔ _; rw [mem_fiveTail_succ_of_fiveTail]; simp

private lemma fivePart_disjoint {k : ℕ} {i j : Fin 5} (hij : i ≠ j) :
    Disjoint (fivePart k i) (fivePart k j) := by
  rw [Set.disjoint_left]
  intro m hmi hmj
  obtain ⟨t, rfl⟩ := fiveTail_eq_exists_mul.mp (fivePart_subset_fiveTail k i hmi)
  rw [mem_fivePart_of_fiveTail] at hmi hmj
  have hu : t % 8 < 8 := Nat.mod_lt t (by decide)
  have ht4 : t % 4 = (t % 8) % 4 := by rw [← Nat.mod_mod_of_dvd t (⟨2, rfl⟩ : 4 ∣ 8)]
  have hijv : i.1 ≠ j.1 := Fin.val_ne_of_ne hij
  omega

/-- Partition of `fiveTail k` into `fiveClassA k`, `fiveClassB k`, `fiveClassC k`, `fiveClassD k`,
and `fiveTail (k + 1)`. -/
theorem fiveTail_eq_union (k : ℕ) :
    fiveTail k =
      fiveClassA k ∪ fiveClassB k ∪ fiveClassC k ∪ fiveClassD k ∪ fiveTail (k + 1) := by
  ext m
  constructor
  · intro hm
    obtain ⟨t, rfl⟩ := fiveTail_eq_exists_mul.mp hm
    have hu : t % 8 < 8 := Nat.mod_lt t (by decide)
    have ht4 : t % 4 = (t % 8) % 4 := by rw [← Nat.mod_mod_of_dvd t (⟨2, rfl⟩ : 4 ∣ 8)]
    rcases (by omega : t % 4 = 1 ∨ t % 8 = 0 ∨ t % 4 = 3 ∨ t % 8 = 4 ∨ t % 4 = 2) with
      h | h | h | h | h
    · left; left; left; left; exact mem_fiveClassA_of_fiveTail.mpr h
    · left; left; left; right; exact mem_fiveClassB_of_fiveTail.mpr h
    · left; left; right; exact mem_fiveClassC_of_fiveTail.mpr h
    · left; right; exact mem_fiveClassD_of_fiveTail.mpr h
    · right; exact mem_fiveTail_succ_of_fiveTail.mpr h
  · rintro ((((hm | hm) | hm) | hm) | hm)
    · exact fivePart_subset_fiveTail k 0 hm
    · exact fivePart_subset_fiveTail k 1 hm
    · exact fivePart_subset_fiveTail k 2 hm
    · exact fivePart_subset_fiveTail k 3 hm
    · exact fivePart_subset_fiveTail k 4 hm

private lemma rSeq_le_of_mem_fiveTail {k m : ℕ} (hm : m ∈ fiveTail k) : rSeq k ≤ m := by
  obtain ⟨t, rfl⟩ := fiveTail_eq_exists_mul.mp hm; omega

private lemma lt_pow_four_succ (m : ℕ) : m < 4 ^ (m + 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have h4 : 4 ^ (m + 1 + 1) = 4 * 4 ^ (m + 1) := by ring
    omega

private lemma not_mem_fiveTail_succ_self (m : ℕ) : m ∉ fiveTail (m + 1) := fun hm ↦ by
  have h1 := rSeq_le_of_mem_fiveTail hm
  have h2 := pow_four_le_rSeq (m + 1)
  have h3 := lt_pow_four_succ m
  omega

private lemma not_mem_r0Set_of_hasSyracusePattern_three {σ : PatternPerm} (hsz : σ.size = 3)
    {m : ℕ} (hm : HasSyracusePattern σ m) : m ∉ r0Set := by
  intro hr0
  rw [hasSyracusePattern_def] at hm
  rcases hm with ⟨hodd, hinj, _⟩
  have hs1 : Nat.collatzSyracuseStep m = 1 :=
    (collatzSyracuseStep_eq_one_iff hodd).mpr (Or.inr hr0)
  have hs2 : Nat.collatzSyracuseStep^[2] m = 1 := by
    rw [Function.iterate_succ_apply', Function.iterate_one, hs1, Nat.collatzSyracuseStep_one]
  have h12 : (⟨1, by omega⟩ : Fin σ.size) = ⟨2, by omega⟩ :=
    hinj (by simp [syracuseTuple_apply, hs1, hs2])
  simp at h12

private lemma mem_fiveTail_dichotomy :
    ∀ (d k m : ℕ), 1 ≤ k → k + d = m + 1 → m ∈ fiveTail k →
      (m ∈ r0Set ∧ Nat.collatzSyracuseStep m = 1 ∧ Nat.collatzSyracuseStep^[2] m = 1) ∨
        (m ∉ r0Set ∧
          (HasSyracusePattern PatternPerm.perm321 m ∨
            HasSyracusePattern PatternPerm.perm312 m)) := by
  intro d
  induction d with
  | zero =>
    intro k m _ hkm hm
    have hk : k = m + 1 := by omega
    subst hk; exact absurd hm (not_mem_fiveTail_succ_self m)
  | succ d ih =>
    intro k m hk hkm hm
    rw [fiveTail_eq_union] at hm
    rcases hm with (((hmA | hmB) | hmC) | hmD) | hmT
    · have h321 := (syracuse_lemma_1 hk ((mem_fiveClassA k m).mp hmA)).2
      exact Or.inr ⟨not_mem_r0Set_of_hasSyracusePattern_three rfl h321, Or.inl h321⟩
    · rcases (syracuse_lemma_2 hk ((mem_fiveClassB k m).mp hmB)).2 with
        ⟨hmr, hs1, hs2⟩ | ⟨_, h321⟩
      · exact Or.inl ⟨mem_r0Set.mpr ⟨k, hk, hmr⟩, hs1, hs2⟩
      · exact Or.inr ⟨not_mem_r0Set_of_hasSyracusePattern_three rfl h321, Or.inl h321⟩
    · have h312 := (syracuse_lemma_3 hk ((mem_fiveClassC k m).mp hmC)).2
      exact Or.inr
        ⟨not_mem_r0Set_of_hasSyracusePattern_three PatternPerm.size_perm312 h312, Or.inr h312⟩
    · have h312 := (syracuse_lemma_4 hk ((mem_fiveClassD k m).mp hmD)).2
      exact Or.inr
        ⟨not_mem_r0Set_of_hasSyracusePattern_three PatternPerm.size_perm312 h312, Or.inr h312⟩
    · exact ih (k + 1) m (by omega) (by omega) hmT

/-- Pointwise dichotomy for $m \equiv 5 \pmod 8$: either $m \in \mathcal{R}_0$ with
$S(m) = S^2(m) = 1$, or $(m, S(m), S^2(m))$ has pattern `(3, 2, 1)` or `(3, 1, 2)`. -/
theorem mod_eight_eq_five_pattern_or_r0Set {m : ℕ} (hm : m % 8 = 5) :
    (m ∈ r0Set ∧ Nat.collatzSyracuseStep m = 1 ∧ Nat.collatzSyracuseStep^[2] m = 1) ∨
      (m ∉ r0Set ∧
        (HasSyracusePattern PatternPerm.perm321 m ∨
          HasSyracusePattern PatternPerm.perm312 m)) :=
  mem_fiveTail_dichotomy m 1 m le_rfl (by omega) (by rw [fiveTail_one]; exact hm)

/-! ### 2. Exact Beatty/Sturmian Subset Thinning -/

private lemma finset_Icc_succ (M : ℕ) :
    Finset.Icc 1 (M + 1) = insert (M + 1) (Finset.Icc 1 M) := by
  ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega

private lemma countingFn_succ_of_mem {S : Set ℕ} {M : ℕ} (h : M + 1 ∈ S) :
    countingFn S (M + 1) = countingFn S M + 1 := by
  classical
  rw [countingFn_def, countingFn_def, finset_Icc_succ, Finset.filter_insert,
    ite_eq_left_iff.mpr (fun hn ↦ absurd h hn),
    Finset.card_insert_of_notMem (fun hm ↦ by simp at hm)]

private lemma countingFn_succ_of_notMem {S : Set ℕ} {M : ℕ} (h : M + 1 ∉ S) :
    countingFn S (M + 1) = countingFn S M := by
  classical
  rw [countingFn_def, countingFn_def, finset_Icc_succ, Finset.filter_insert,
    ite_eq_right_iff.mpr (fun hm ↦ absurd hm h)]

private lemma floor_mul_succ_le {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (n : ℕ) :
    Nat.floor (((n + 1 : ℕ) : ℝ) * r) ≤ Nat.floor ((n : ℝ) * r) + 1 := by
  have hlt1 : (n : ℝ) * r < (Nat.floor ((n : ℝ) * r) : ℝ) + 1 :=
    Nat.lt_floor_add_one ((n : ℝ) * r)
  have hlt2 : ((n + 1 : ℕ) : ℝ) * r < ((Nat.floor ((n : ℝ) * r) + 2 : ℕ) : ℝ) := by
    push_cast; linarith
  have hfloor : Nat.floor (((n + 1 : ℕ) : ℝ) * r) < Nat.floor ((n : ℝ) * r) + 2 :=
    (Nat.floor_lt (by positivity)).mpr hlt2
  omega

/-- Exact Beatty/Sturmian subset-thinning helper: if `A` has positive relative density `d` in
`omegaSet` and `0 < c ≤ d`, then there is a subset `B ⊆ A` of relative density `c` in `omegaSet`.
-/
theorem exists_subset_hasRelativeDensity_of_le {A : Set ℕ} {c d : ℝ}
    (hc : 0 < c) (hcd : c ≤ d) (hA : HasRelativeDensity A omegaSet d) :
    ∃ B : Set ℕ, B ⊆ A ∧ HasRelativeDensity B omegaSet c := by
  have hd_pos : 0 < d := hc.trans_le hcd
  let r : ℝ := c / d
  have hr0 : 0 ≤ r := div_nonneg hc.le hd_pos.le
  have hr1 : r ≤ 1 := (div_le_one hd_pos).mpr hcd
  let B : Set ℕ :=
    {m : ℕ | m ∈ A ∧
      Nat.floor (((countingFn A m - 1 : ℕ) : ℝ) * r) < Nat.floor ((countingFn A m : ℝ) * r)}
  refine ⟨B, fun _ hm ↦ hm.1, ?_⟩
  have hcount : ∀ M : ℕ, countingFn B M = Nat.floor ((countingFn A M : ℝ) * r) := by
    intro M
    induction M with
    | zero => simp [countingFn_def]
    | succ M ih =>
      by_cases hA_mem : M + 1 ∈ A
      · have hA_succ : countingFn A (M + 1) = countingFn A M + 1 := countingFn_succ_of_mem hA_mem
        have hB_iff : M + 1 ∈ B ↔
            Nat.floor ((countingFn A M : ℝ) * r) <
              Nat.floor (((countingFn A M + 1 : ℕ) : ℝ) * r) := by
          simp only [B, Set.mem_ofPred_eq, hA_mem, true_and, hA_succ, Nat.add_sub_cancel]
        have hmono : Nat.floor ((countingFn A M : ℝ) * r) ≤
            Nat.floor (((countingFn A M + 1 : ℕ) : ℝ) * r) :=
          Nat.floor_mono (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_succ _) hr0)
        have hstep := floor_mul_succ_le hr0 hr1 (countingFn A M)
        by_cases hlt :
            Nat.floor ((countingFn A M : ℝ) * r) <
              Nat.floor (((countingFn A M + 1 : ℕ) : ℝ) * r)
        · rw [countingFn_succ_of_mem (hB_iff.mpr hlt), ih, hA_succ]; omega
        · rw [countingFn_succ_of_notMem (fun h ↦ hlt (hB_iff.mp h)), ih, hA_succ]; omega
      · have hA_succ := countingFn_succ_of_notMem hA_mem
        rw [countingFn_succ_of_notMem (fun h ↦ hA_mem (Set.mem_ofPred_eq.mp h).1), ih, hA_succ]
  rw [hasRelativeDensity_def] at hA ⊢
  have hmul : Filter.Tendsto
      (fun M : ℕ ↦ ((countingFn A M : ℝ) / (countingFn omegaSet M : ℝ)) * r)
      Filter.atTop (nhds c) := by
    have hprod := hA.mul_const r
    have hdc : d * r = c := by dsimp only [r]; field_simp
    rwa [hdc] at hprod
  have hinv_zero :
      Filter.Tendsto (fun M : ℕ ↦ (1 : ℝ) / (countingFn omegaSet M : ℝ))
        Filter.atTop (nhds 0) := by
    have htop : Filter.Tendsto (fun M : ℕ ↦ countingFn omegaSet M) Filter.atTop Filter.atTop := by
      refine Filter.tendsto_atTop_atTop.mpr fun b ↦ ⟨2 * b, fun M hM ↦ ?_⟩
      rw [countingFn_omegaSet]; omega
    exact (tendsto_const_div_atTop_nhds_zero_nat 1).comp htop
  have hlo : Filter.Tendsto
      (fun M : ℕ ↦
        ((countingFn A M : ℝ) / (countingFn omegaSet M : ℝ)) * r -
          1 / (countingFn omegaSet M : ℝ))
      Filter.atTop (nhds c) := by
    simpa using hmul.sub hinv_zero
  have hX : ∀ M : ℕ, 1 ≤ M → (0 : ℝ) < (countingFn omegaSet M : ℝ) := fun M hM ↦ by
    rw [countingFn_omegaSet]; exact_mod_cast (by omega : 0 < (M + 1) / 2)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hmul ?_ ?_
  · refine Filter.eventually_atTop.mpr ⟨1, fun M hM ↦ ?_⟩
    have hlt := Nat.lt_floor_add_one ((countingFn A M : ℝ) * r)
    rw [← hcount M] at hlt
    have hdiv := div_le_div_of_nonneg_right
      (by linarith : (countingFn A M : ℝ) * r - 1 ≤ (countingFn B M : ℝ)) (hX M hM).le
    rw [sub_div, mul_div_right_comm] at hdiv
    exact hdiv
  · refine Filter.eventually_atTop.mpr ⟨1, fun M hM ↦ ?_⟩
    have hle : (countingFn B M : ℝ) ≤ (countingFn A M : ℝ) * r := by
      rw [hcount M]; exact Nat.floor_le (by positivity)
    have hdiv := div_le_div_of_nonneg_right hle (hX M hM).le
    rw [mul_div_right_comm] at hdiv
    exact hdiv

/-! ### 3. Level-`K` Approximations and Section 4 Main Theorem -/

/-- Level-`K` union of congruence classes in `m ≡ 5 (mod 8)` with pattern `(3, 2, 1)`. -/
def approx321 (K : ℕ) : Set ℕ :=
  ⋃ k ∈ Finset.Icc 1 K, (fiveClassA k ∪ (fiveClassB k \ {rSeq k}))
/-- Definitional unfolding of `approx321`. -/
lemma approx321_def (K : ℕ) :
    approx321 K = ⋃ k ∈ Finset.Icc 1 K, (fiveClassA k ∪ (fiveClassB k \ {rSeq k})) := by rfl
/-- Membership characterization for `approx321`. -/
@[simp] theorem mem_approx321 (K m : ℕ) :
    m ∈ approx321 K ↔
      ∃ k ∈ Finset.Icc 1 K, m ∈ fiveClassA k ∨ (m ∈ fiveClassB k ∧ m ≠ rSeq k) := by
  simp only [approx321, Set.mem_iUnion, exists_prop, Set.mem_union, Set.mem_sdiff,
    Set.mem_singleton_iff]

/-- Level-`K` union of congruence classes in `m ≡ 5 (mod 8)` with pattern `(3, 1, 2)`. -/
def approx312 (K : ℕ) : Set ℕ := ⋃ k ∈ Finset.Icc 1 K, (fiveClassC k ∪ fiveClassD k)
/-- Definitional unfolding of `approx312`. -/
lemma approx312_def (K : ℕ) :
    approx312 K = ⋃ k ∈ Finset.Icc 1 K, (fiveClassC k ∪ fiveClassD k) := by rfl
/-- Membership characterization for `approx312`. -/
@[simp] theorem mem_approx312 (K m : ℕ) :
    m ∈ approx312 K ↔ ∃ k ∈ Finset.Icc 1 K, m ∈ fiveClassC k ∨ m ∈ fiveClassD k := by
  simp only [approx312, Set.mem_iUnion, exists_prop, Set.mem_union]

private lemma approx321_subset (K : ℕ) :
    approx321 K ⊆ syracusePatternSet PatternPerm.perm321 ∩ {m : ℕ | m % 8 = 5} := by
  intro m hm
  rw [mem_approx321] at hm
  rcases hm with ⟨k, hk, hmA | ⟨hmB, hmne⟩⟩
  · have h1 := syracuse_lemma_1 (Finset.mem_Icc.mp hk).1 ((mem_fiveClassA k m).mp hmA)
    exact ⟨(mem_syracusePatternSet _ m).mpr h1.2, h1.1⟩
  · have h2 := syracuse_lemma_2 (Finset.mem_Icc.mp hk).1 ((mem_fiveClassB k m).mp hmB)
    rcases h2.2 with ⟨rfl, _⟩ | ⟨_, h321⟩
    · exact absurd rfl hmne
    · exact ⟨(mem_syracusePatternSet _ m).mpr h321, h2.1⟩

private lemma approx312_subset (K : ℕ) :
    approx312 K ⊆ syracusePatternSet PatternPerm.perm312 ∩ {m : ℕ | m % 8 = 5} := by
  intro m hm
  rw [mem_approx312] at hm
  rcases hm with ⟨k, hk, hmC | hmD⟩
  · have h3 := syracuse_lemma_3 (Finset.mem_Icc.mp hk).1 ((mem_fiveClassC k m).mp hmC)
    exact ⟨(mem_syracusePatternSet _ m).mpr h3.2, h3.1⟩
  · have h4 := syracuse_lemma_4 (Finset.mem_Icc.mp hk).1 ((mem_fiveClassD k m).mp hmD)
    exact ⟨(mem_syracusePatternSet _ m).mpr h4.2, h4.1⟩

private lemma zero_not_mem_fivePart (k : ℕ) (i : Fin 5) : 0 ∉ fivePart k i := fun h0 ↦ by
  have hle := rSeq_le_of_mem_fiveTail (fivePart_subset_fiveTail k i h0)
  have h4 : 1 ≤ 4 ^ k := Nat.one_le_pow k 4 (by decide)
  have hr := pow_four_le_rSeq k
  omega

private lemma disjoint_fivePart_lt {k l : ℕ} (hkl : k < l) (i j : Fin 5) (hi : i.1 < 4) :
    Disjoint (fivePart k i) (fivePart l j) := by
  have hsub : fivePart l j ⊆ fiveTail (k + 1) :=
    (fivePart_subset_fiveTail l j).trans (fiveTail_le_subset_fiveTail hkl)
  exact (fivePart_disjoint (k := k) (i := i) (j := 4) (fun h ↦ by simp [h] at hi)).mono_right hsub

private lemma disjoint_union_fivePart_lt {k l : ℕ} (hkl : k < l) (a b c d : Fin 5)
    (ha : a.1 < 4) (hb : b.1 < 4) :
    Disjoint (fivePart k a ∪ fivePart k b) (fivePart l c ∪ fivePart l d) :=
  ((disjoint_fivePart_lt hkl a c ha).union_right (disjoint_fivePart_lt hkl a d ha)).union_left
    ((disjoint_fivePart_lt hkl b c hb).union_right (disjoint_fivePart_lt hkl b d hb))

private lemma approx321_pairwiseDisjoint :
    (Set.univ : Set ℕ).PairwiseDisjoint fun k ↦ fiveClassA k ∪ (fiveClassB k \ {rSeq k}) := by
  intro k _ l _ hkl
  wlog hlt : k < l generalizing k l
  · exact (this (Set.mem_univ l) (Set.mem_univ k) hkl.symm (by omega)).symm
  exact (disjoint_union_fivePart_lt hlt 0 1 0 1 (by decide) (by decide)).mono
    (Set.union_subset_union_right _ Set.sdiff_subset)
    (Set.union_subset_union_right _ Set.sdiff_subset)

private lemma approx312_pairwiseDisjoint :
    (Set.univ : Set ℕ).PairwiseDisjoint fun k ↦ fiveClassC k ∪ fiveClassD k := by
  intro k _ l _ hkl
  wlog hlt : k < l generalizing k l
  · exact (this (Set.mem_univ l) (Set.mem_univ k) hkl.symm (by omega)).symm
  exact disjoint_union_fivePart_lt hlt 2 3 2 3 (by decide) (by decide)

private lemma hasRelativeDensity_modEq_omega {q r : ℕ} (hq : q ≠ 0) (hq2 : 2 ∣ q) (hr : Odd r) :
    HasRelativeDensity {m : ℕ | m ≡ r [MOD q]} omegaSet (2 / (q : ℝ)) := by
  have heq : {m : ℕ | m ≡ r [MOD q]} = {m : ℕ | Odd m ∧ m % q = r % q} := by
    ext m
    change m % q = r % q ↔ Odd m ∧ m % q = r % q
    refine ⟨fun h ↦ ⟨?_, h⟩, fun h ↦ h.2⟩
    rw [Nat.odd_iff, ← Nat.mod_mod_of_dvd m hq2, h, Nat.mod_mod_of_dvd r hq2, ← Nat.odd_iff]
    exact hr
  rw [heq]
  exact hasRelativeDensity_mod_omega hq hq2 hr

private lemma hasRelativeDensity_two_mul_pow_four_succ {k r : ℕ} (hr : Odd r) :
    HasRelativeDensity {m : ℕ | m ≡ r [MOD 2 * 4 ^ (k + 1)]} omegaSet
      (1 / (4 : ℝ) ^ (k + 1)) := by
  have h := hasRelativeDensity_modEq_omega (q := 2 * 4 ^ (k + 1)) (by positivity)
    ⟨4 ^ (k + 1), rfl⟩ hr
  have hval : (2 : ℝ) / ((2 * 4 ^ (k + 1) : ℕ) : ℝ) = 1 / (4 : ℝ) ^ (k + 1) := by
    push_cast
    have h4 : (4 : ℝ) ^ (k + 1) ≠ 0 := by positivity
    field_simp
  rwa [hval] at h

private lemma hasRelativeDensity_pow_four_add_two {k r : ℕ} (hr : Odd r) :
    HasRelativeDensity {m : ℕ | m ≡ r [MOD 4 ^ (k + 2)]} omegaSet (2 / (4 : ℝ) ^ (k + 2)) := by
  have h := hasRelativeDensity_modEq_omega (q := 4 ^ (k + 2)) (by positivity)
    ⟨2 * 4 ^ (k + 1), by ring⟩ hr
  have hval : (2 : ℝ) / ((4 ^ (k + 2) : ℕ) : ℝ) = 2 / (4 : ℝ) ^ (k + 2) := by push_cast; rfl
  rwa [hval] at h

private lemma level_density_eq {k : ℕ} (hk : 1 ≤ k) :
    (1 : ℝ) / (4 : ℝ) ^ (k + 1) + 2 / (4 : ℝ) ^ (k + 2) =
      (1 / 8 : ℝ) * ((1 / 4 : ℝ) ^ (k - 1) - (1 / 4 : ℝ) ^ k) := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  simp only [Nat.add_sub_cancel, one_div, inv_pow, pow_add, pow_one]
  have h4 : (4 : ℝ) ^ j ≠ 0 := by positivity
  field_simp; ring

private lemma fiveClassB_sdiff_density (k : ℕ) :
    HasRelativeDensity (fiveClassB k \ {rSeq k}) omegaSet (2 / (4 : ℝ) ^ (k + 2)) := by
  have h := hasRelativeDensity_pow_four_add_two (k := k) (odd_rSeq k)
  rw [← fiveClassB_def] at h
  have h0B : 0 ∉ fiveClassB k := zero_not_mem_fivePart k 1
  have h0B' : 0 ∉ fiveClassB k \ {rSeq k} := fun hm ↦ h0B hm.1
  have hfin : (fiveClassB k ∆ (fiveClassB k \ {rSeq k})).Finite := by
    refine (Set.finite_singleton (rSeq k)).subset fun m hm ↦ ?_
    simp only [Set.mem_symmDiff, Set.mem_sdiff, Set.mem_singleton_iff] at hm ⊢
    rcases hm with ⟨hmB, hnot⟩ | ⟨hmB, hnot⟩
    · by_contra hne; exact hnot ⟨hmB, hne⟩
    · exact absurd hmB.1 hnot
  exact HasRelativeDensity.congr_symmDiff_omega h0B h0B' hfin h

private lemma sum_Icc_telescope (K : ℕ) :
    ∑ k ∈ Finset.Icc 1 K, (1 / 8 : ℝ) * ((1 / 4 : ℝ) ^ (k - 1) - (1 / 4 : ℝ) ^ k) =
      (1 / 8 : ℝ) * (1 - (1 / 4 : ℝ) ^ K) := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ K + 1), ih, Nat.add_sub_cancel]; ring

private lemma approx321_density (K : ℕ) :
    HasRelativeDensity (approx321 K) omegaSet ((1 / 8 : ℝ) * (1 - (1 / 4 : ℝ) ^ K)) := by
  rw [approx321_def, ← sum_Icc_telescope K]
  refine hasRelativeDensity_biUnion_omega (Finset.Icc 1 K) ?_
    (fun i _ j _ hij ↦ approx321_pairwiseDisjoint (Set.mem_univ i) (Set.mem_univ j) hij) ?_
  · rintro k _ (hmA | ⟨hmB, _⟩)
    · exact zero_not_mem_fivePart k 0 hmA
    · exact zero_not_mem_fivePart k 1 hmB
  · intro k hk
    have hdisj : Disjoint (fiveClassA k) (fiveClassB k \ {rSeq k}) :=
      Disjoint.mono_right Set.sdiff_subset
        (fivePart_disjoint (k := k) (i := 0) (j := 1) (by decide))
    have hrA : Odd (rSeq k + 2 * 4 ^ k) :=
      (odd_rSeq k).add_even (Even.mul_right (by decide : Even 2) (4 ^ k))
    have hA := hasRelativeDensity_two_mul_pow_four_succ (k := k) hrA
    have h0B : 0 ∉ fiveClassB k \ {rSeq k} := fun ⟨hmB, _⟩ ↦ zero_not_mem_fivePart k 1 hmB
    rw [← fiveClassA_def] at hA
    rw [← level_density_eq (Finset.mem_Icc.mp hk).1]
    exact hA.union_disjoint_omega (zero_not_mem_fivePart k 0) h0B hdisj (fiveClassB_sdiff_density k)

private lemma approx312_density (K : ℕ) :
    HasRelativeDensity (approx312 K) omegaSet ((1 / 8 : ℝ) * (1 - (1 / 4 : ℝ) ^ K)) := by
  rw [approx312_def, ← sum_Icc_telescope K]
  refine hasRelativeDensity_biUnion_omega (Finset.Icc 1 K) ?_
    (fun i _ j _ hij ↦ approx312_pairwiseDisjoint (Set.mem_univ i) (Set.mem_univ j) hij) ?_
  · rintro k _ (hmC | hmD)
    · exact zero_not_mem_fivePart k 2 hmC
    · exact zero_not_mem_fivePart k 3 hmD
  · intro k hk
    have hdisj : Disjoint (fiveClassC k) (fiveClassD k) :=
      fivePart_disjoint (k := k) (i := 2) (j := 3) (by decide)
    have hrC : Odd (rSeq (k + 1) + 2 * 4 ^ k) :=
      (odd_rSeq (k + 1)).add_even (Even.mul_right (by decide : Even 2) (4 ^ k))
    have hrD : Odd (rSeq (k + 1) + 4 ^ (k + 1)) :=
      (odd_rSeq (k + 1)).add_even ⟨2 * 4 ^ k, by ring⟩
    have hC := hasRelativeDensity_two_mul_pow_four_succ (k := k) hrC
    have hD := hasRelativeDensity_pow_four_add_two (k := k) hrD
    rw [← fiveClassC_def] at hC
    rw [← fiveClassD_def] at hD
    rw [← level_density_eq (Finset.mem_Icc.mp hk).1]
    exact hC.union_disjoint_omega (zero_not_mem_fivePart k 2) (zero_not_mem_fivePart k 3) hdisj hD

private lemma hasRelativeDensity_five_patterns :
    HasRelativeDensity (syracusePatternSet PatternPerm.perm312 ∩ {m : ℕ | m % 8 = 5}) omegaSet
        (1 / 8) ∧
      HasRelativeDensity (syracusePatternSet PatternPerm.perm321 ∩ {m : ℕ | m % 8 = 5}) omegaSet
        (1 / 8) := by
  let S312 := syracusePatternSet PatternPerm.perm312 ∩ {m : ℕ | m % 8 = 5}
  let S321 := syracusePatternSet PatternPerm.perm321 ∩ {m : ℕ | m % 8 = 5}
  let W : Set ℕ := {m : ℕ | Odd m ∧ m % 8 = 5}
  let R : Fin 2 → Set ℕ := fun i ↦ if i.1 = 0 then S312 else S321
  let α : Fin 2 → ℝ := fun _ ↦ 1 / 8
  have hW_dens : HasRelativeDensity W omegaSet (1 / 4) := by
    have h := hasRelativeDensity_mod_omega (q := 8) (by decide) (by decide) (r := 5) (by decide)
    norm_num at h; exact h
  have hpart : W = r0Set ∪ ⋃ i : Fin 2, R i := by
    ext m
    simp only [Set.mem_union, Set.mem_iUnion, Fin.exists_fin_two]
    dsimp only [R, S312, S321, W]
    simp only [Fin.val_zero, ↓reduceIte, Fin.val_one, one_ne_zero, Set.mem_inter_iff,
      mem_syracusePatternSet, Set.mem_ofPred_eq]
    refine ⟨fun ⟨_, hm5⟩ ↦ ?_, ?_⟩
    · rcases mod_eight_eq_five_pattern_or_r0Set hm5 with ⟨hr0, _⟩ | ⟨_, h321 | h312⟩
      · exact Or.inl hr0
      · exact Or.inr (Or.inr ⟨h321, hm5⟩)
      · exact Or.inr (Or.inl ⟨h312, hm5⟩)
    · rintro (hr0 | ⟨_, hm5⟩ | ⟨_, hm5⟩)
      · have hm5 := mod_eight_of_mem_r0Set hr0
        exact ⟨(pos_and_odd_of_mod_eight_eq_five hm5).2, hm5⟩
      · exact ⟨(pos_and_odd_of_mod_eight_eq_five hm5).2, hm5⟩
      · exact ⟨(pos_and_odd_of_mod_eight_eq_five hm5).2, hm5⟩
  have hdisj₀ : ∀ i : Fin 2, Disjoint r0Set (R i) := by
    intro i; rw [Set.disjoint_left]; intro m hr0 hmR
    rcases i with ⟨v, hv⟩; rcases (by omega : v = 0 ∨ v = 1) with rfl | rfl
    · change m ∈ S312 at hmR
      exact not_mem_r0Set_of_hasSyracusePattern_three PatternPerm.size_perm312
        ((mem_syracusePatternSet _ m).mp hmR.1) hr0
    · change m ∈ S321 at hmR
      exact not_mem_r0Set_of_hasSyracusePattern_three rfl
        ((mem_syracusePatternSet _ m).mp hmR.1) hr0
  have hdisj : Pairwise fun i j : Fin 2 ↦ Disjoint (R i) (R j) := by
    intro i j hij
    have hd : Disjoint S312 S321 := (disjoint_syracusePatternSet_of_ne (by decide)
      (by decide)).mono Set.inter_subset_left Set.inter_subset_left
    rcases i with ⟨v, hv⟩; rcases j with ⟨w, hw⟩
    rcases (by omega : v = 0 ∨ v = 1) with rfl | rfl <;>
      rcases (by omega : w = 0 ∨ w = 1) with rfl | rfl
    · exact absurd rfl hij
    · exact hd
    · exact hd.symm
    · exact absurd rfl hij
  have happrox : ∀ ε : ℝ, 0 < ε → (∀ i : Fin 2, ε < α i) →
      ∀ i : Fin 2, ∃ R_eps : Set ℕ, R_eps ⊆ R i ∧ HasRelativeDensity R_eps omegaSet (α i - ε) := by
    intro ε hε hlt i
    have hε8 : ε < 1 / 8 := by simpa [α] using hlt 0
    obtain ⟨K, hK⟩ := exists_pow_lt_of_lt_one (by positivity : (0 : ℝ) < 8 * ε)
      (by norm_num : (1 / 4 : ℝ) < 1)
    have hc_pos : 0 < 1 / 8 - ε := by linarith
    have hcd : 1 / 8 - ε ≤ (1 / 8 : ℝ) * (1 - (1 / 4 : ℝ) ^ K) := by linarith
    rcases i with ⟨v, hv⟩; rcases (by omega : v = 0 ∨ v = 1) with rfl | rfl
    · obtain ⟨B, hBA, hBd⟩ :=
        exists_subset_hasRelativeDensity_of_le hc_pos hcd (approx312_density K)
      exact ⟨B, hBA.trans (approx312_subset K), hBd⟩
    · obtain ⟨B, hBA, hBd⟩ :=
        exists_subset_hasRelativeDensity_of_le hc_pos hcd (approx321_density K)
      exact ⟨B, hBA.trans (approx321_subset K), hBd⟩
  have hres := relativeDensity_partition_of_subsets (ht := by decide) (hω := by norm_num)
    hW_dens hpart hdisj₀ hdisj (fun _ ↦ by norm_num [α])
    (by simp [α]; norm_num) hasRelativeDensity_r0Set_zero happrox
  exact ⟨hres 0, hres 1⟩

/-- Dichotomy and relative densities for $m \equiv 5 \pmod 8$: either $m \in \mathcal{R}_0$ with
$(m, S(m), S^2(m)) = (m, 1, 1)$ or $(m, S(m), S^2(m))$ has permutation pattern `(3, 2, 1)` or
`(3, 1, 2)`, and each pattern has relative density `1 / 8` in `omegaSet` within the class
$m \equiv 5 \pmod 8$. -/
theorem theorem_triples_five :
    (∀ m : ℕ, m % 8 = 5 → m ∈ r0Set →
      Nat.collatzSyracuseStep m = 1 ∧ Nat.collatzSyracuseStep^[2] m = 1) ∧
    (∀ m : ℕ, m % 8 = 5 → m ∉ r0Set →
      HasSyracusePattern PatternPerm.perm321 m ∨
        HasSyracusePattern PatternPerm.perm312 m) ∧
    HasRelativeDensity (syracusePatternSet PatternPerm.perm321 ∩ {m : ℕ | m % 8 = 5})
      omegaSet (1 / 8) ∧
    HasRelativeDensity (syracusePatternSet PatternPerm.perm312 ∩ {m : ℕ | m % 8 = 5})
      omegaSet (1 / 8) := by
  refine ⟨fun m hm hr0 ↦ ?_, fun m hm hnr0 ↦ ?_,
    hasRelativeDensity_five_patterns.2, hasRelativeDensity_five_patterns.1⟩
  · rcases mod_eight_eq_five_pattern_or_r0Set hm with ⟨_, h⟩ | ⟨hnr0, _⟩
    · exact h
    · exact absurd hr0 hnr0
  · rcases mod_eight_eq_five_pattern_or_r0Set hm with ⟨hr0, _⟩ | ⟨_, hpat⟩
    · exact absurd hr0 hnr0
    · exact hpat

/-! ### 4. Full Length-3 Pattern Characterizations and Theorem 1 (`Syracuse:theorem:triples`) -/

private lemma syracusePatternSet_eq_inter_not_five {σ : PatternPerm} (hsz : σ.size = 3)
    (hne321 : σ ≠ PatternPerm.perm321) (hne312 : σ ≠ PatternPerm.perm312) :
    syracusePatternSet σ = syracusePatternSet σ ∩ {m : ℕ | m % 8 ≠ 5} := by
  ext m
  simp only [Set.mem_inter_iff, mem_syracusePatternSet, Set.mem_ofPred_eq, iff_self_and]
  intro hm hm5
  rcases mod_eight_eq_five_pattern_or_r0Set hm5 with ⟨hr0, _⟩ | ⟨_, h321 | h312⟩
  · exact not_mem_r0Set_of_hasSyracusePattern_three hsz hm hr0
  · exact Set.disjoint_left.mp
      (disjoint_syracusePatternSet_of_ne (hsz.trans (rfl : (3 : ℕ) = PatternPerm.perm321.size))
        hne321) ((mem_syracusePatternSet _ m).mpr hm) ((mem_syracusePatternSet _ m).mpr h321)
  · exact Set.disjoint_left.mp
      (disjoint_syracusePatternSet_of_ne (hsz.trans PatternPerm.size_perm312.symm) hne312)
      ((mem_syracusePatternSet _ m).mpr hm) ((mem_syracusePatternSet _ m).mpr h312)

/-- Full characterization of `(1, 2, 3)`: odd positive integers congruent to `7 (mod 8)`. -/
theorem syracusePatternSet_perm123_eq :
    syracusePatternSet PatternPerm.perm123 = {m : ℕ | Odd m ∧ m % 8 = 7} := by
  rw [syracusePatternSet_eq_inter_not_five rfl (by decide) (by decide),
    syracusePatternSet_perm123_inter_not_five_eq]

/-- Full characterization of `(2, 1, 3)`: odd positive integers congruent to `9 (mod 16)`. -/
theorem syracusePatternSet_perm213_eq :
    syracusePatternSet PatternPerm.perm213 = {m : ℕ | Odd m ∧ m % 16 = 9} := by
  rw [syracusePatternSet_eq_inter_not_five PatternPerm.size_perm213 (by decide) (by decide),
    syracusePatternSet_perm213_inter_not_five_eq]

/-- Full characterization of `(1, 3, 2)`: odd positive integers congruent to `11 (mod 16)`. -/
theorem syracusePatternSet_perm132_eq :
    syracusePatternSet PatternPerm.perm132 = {m : ℕ | Odd m ∧ m % 16 = 11} := by
  rw [syracusePatternSet_eq_inter_not_five PatternPerm.size_perm132 (by decide) (by decide),
    syracusePatternSet_perm132_inter_not_five_eq]

/-- Full characterization of `(2, 3, 1)`: odd positive integers congruent to `3 (mod 16)`. -/
theorem syracusePatternSet_perm231_eq :
    syracusePatternSet PatternPerm.perm231 = {m : ℕ | Odd m ∧ m % 16 = 3} := by
  rw [syracusePatternSet_eq_inter_not_five PatternPerm.size_perm231 (by decide) (by decide),
    syracusePatternSet_perm231_inter_not_five_eq]

/-- Inclusion of `(3, 1, 2)` in odd integers congruent to `5 (mod 8)`. -/
theorem syracusePatternSet_perm312_subset_mod_eight_five :
    syracusePatternSet PatternPerm.perm312 ⊆ {m : ℕ | Odd m ∧ m % 8 = 5} := by
  intro m hm
  have hodd : Odd m := mem_omegaSet.mp (syracusePatternSet_subset_omegaSet _ hm)
  by_contra hnot
  exact not_hasSyracusePattern_perm312_of_mod_eight_ne_five (fun h5 ↦ hnot ⟨hodd, h5⟩)
    ((mem_syracusePatternSet _ m).mp hm)

/-- Full decomposition of `(3, 2, 1)` into $m \equiv 5 \pmod 8$ and $m \equiv 1 \pmod{16}$,
$m > 1$. -/
theorem syracusePatternSet_perm321_eq_union :
    syracusePatternSet PatternPerm.perm321 =
      (syracusePatternSet PatternPerm.perm321 ∩ {m : ℕ | m % 8 = 5}) ∪
        {m : ℕ | Odd m ∧ m % 16 = 1 ∧ 1 < m} := by
  rw [← syracusePatternSet_perm321_inter_not_five_eq]
  ext m; simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_ofPred_eq]; tauto

/-- Exact permutation densities of all six length-3 Syracuse permutation patterns. -/
theorem theorem_triples :
    HasPermDensity PatternPerm.perm123 (1 / 4) ∧
      HasPermDensity PatternPerm.perm132 (1 / 8) ∧
      HasPermDensity PatternPerm.perm213 (1 / 8) ∧
      HasPermDensity PatternPerm.perm231 (1 / 8) ∧
      HasPermDensity PatternPerm.perm312 (1 / 8) ∧
      HasPermDensity PatternPerm.perm321 (1 / 4) := by
  simp only [hasPermDensity_iff_hasRelativeDensity]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [syracusePatternSet_eq_inter_not_five rfl (by decide) (by decide)]
    exact theorem_triples_not_five_densities.1
  · rw [syracusePatternSet_eq_inter_not_five PatternPerm.size_perm132 (by decide) (by decide)]
    exact theorem_triples_not_five_densities.2.2.1
  · rw [syracusePatternSet_eq_inter_not_five PatternPerm.size_perm213 (by decide) (by decide)]
    exact theorem_triples_not_five_densities.2.1
  · rw [syracusePatternSet_eq_inter_not_five PatternPerm.size_perm231 (by decide) (by decide)]
    exact theorem_triples_not_five_densities.2.2.2.1
  · have heq : syracusePatternSet PatternPerm.perm312 =
        syracusePatternSet PatternPerm.perm312 ∩ {m : ℕ | m % 8 = 5} := by
      ext m; exact ⟨fun hm ↦ ⟨hm, (syracusePatternSet_perm312_subset_mod_eight_five hm).2⟩, (·.1)⟩
    rw [heq]; exact theorem_triples_five.2.2.2
  · rw [syracusePatternSet_perm321_eq_union]
    have hdisj : Disjoint (syracusePatternSet PatternPerm.perm321 ∩ {m : ℕ | m % 8 = 5})
        {m : ℕ | Odd m ∧ m % 16 = 1 ∧ 1 < m} := by
      rw [Set.disjoint_left]; intro m ha hb
      have h5 : m % 8 = 5 := ha.2; have h1 : m % 16 = 1 := hb.2.1; omega
    have hnot5 : HasRelativeDensity {m : ℕ | Odd m ∧ m % 16 = 1 ∧ 1 < m} omegaSet (1 / 8) := by
      rw [← syracusePatternSet_perm321_inter_not_five_eq]
      exact theorem_triples_not_five_densities.2.2.2.2
    have h0a : 0 ∉ syracusePatternSet PatternPerm.perm321 ∩ {m : ℕ | m % 8 = 5} :=
      fun h ↦ zero_not_mem_syracusePatternSet PatternPerm.perm321 h.1
    have h0b : 0 ∉ {m : ℕ | Odd m ∧ m % 16 = 1 ∧ 1 < m} := fun h ↦ by simp at h
    have hunion := theorem_triples_five.2.2.1.union_disjoint_omega h0a h0b hdisj hnot5
    norm_num at hunion; exact hunion

end Papers.arxiv_2308_00644
