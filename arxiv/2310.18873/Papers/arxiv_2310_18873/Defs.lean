module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
   Pintu Debnath and Sayan Goswami, "Combined exponential patterns in multiplicative IP* sets",
   arXiv:2310.18873 (v1), https://arxiv.org/abs/2310.18873. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md. -/

public import PaperLib.Combinatorics.IPSet.StoneCech

/-!
# Exponential Pattern Families and Multiplicative `IP*` Pullbacks

This module formalizes the bounded and infinite exponential pattern families and the multiplicative
and additive `IP*` pullback lemmas from Section 1 and Subsection 2.1 of Pintu Debnath and Sayan
Goswami, *"Combined exponential patterns in multiplicative $IP^{\star}$ sets"*
(`arXiv:2310.18873v1`):

1. **Exponential pattern sets (`Hindman`)**:
   - `Hindman.expTowerList`: right-nested exponential tower $a_k^{a_{k-1}^{\iddots^{a_1}}}$ on
     `List ℕ+`, returning `a_1` on `[a_1]` and `a_k ^ (expTowerList [a_1, ..., a_{k-1}])` on
     `[a_1, ..., a_{k-1}, a_k]`.
   - `Hindman.expBaseProdList`: base-to-product exponential evaluation $a_1^{a_2 \cdots a_k}$ on
     `List ℕ+`.
   - `Hindman.expPatternOneFin` ($\mathrm{EXP}_1(\langle x_n \rangle_{n=1}^N)$),
     `Hindman.expPatternTwoFin` ($\mathrm{EXP}_2(\langle x_n \rangle_{n=1}^N)$),
     `Hindman.expPatternOne` ($\mathrm{EXP}_1(\langle x_n \rangle_{n=1}^\infty)$), and
     `Hindman.expPatternTwo` ($\mathrm{EXP}_2(\langle x_n \rangle_{n=1}^\infty)$), together with
     concrete minimum-index, finiteness, prefix-exhaustion, and right-extension (`Fin.snoc`)
     characterizations.
2. **Exponential pullbacks (`Set`)**:
   - Sisto's base-exponent pullback (`Set.IsInjMulIPStar.isIPStar_pow_right` and
     `Set.IsMulIPStar.isIPStar_pow_right`, cited at line 240 from Sisto 2011, Lemma 13): for
     `2 ≤ z`, `{m : ℕ+ | z ^ (m : ℕ) ∈ A}` is an additive `IP*`-set whenever `A` is an
     injective-sequence or unrestricted multiplicative `IP*`-set (`IsInjMulIPStar` or
     `IsMulIPStar`). When `z = 1` and `1 ∉ A` (such as `A = ℕ+ \ {1}`),
     `{m | 1 ^ (m : ℕ) ∈ A} = ∅` is not `IP*`, so `2 ≤ z` is sharp for `IsInjMulIPStar`
     (`Set.not_isIPStar_pow_right_one_compl_singleton_one`).
   - Power-map pullback (`Set.IsInjMulIPStar.preimage_pow_left` and
     `Set.IsMulIPStar.preimage_pow_left`, line 239): `{n : ℕ+ | n ^ (z : ℕ) ∈ A}` is a
     multiplicative `IP*`-set for every `z : ℕ+`.

## Main declarations

- `Hindman.expTowerList`, `Hindman.expTowerList_singleton`, `Hindman.expTowerList_concat`,
  `Hindman.two_le_expTowerList`.
- `Hindman.expBaseProdList`, `Hindman.expBaseProdList_singleton`, `Hindman.expBaseProdList_concat`,
  `Hindman.two_le_expBaseProdList`.
- `Hindman.expPatternOneFin`, `Hindman.expPatternTwoFin`, `Hindman.expPatternOne`,
  `Hindman.expPatternTwo`, `Hindman.mem_expPatternTwo_iff_exists_min_finset`.
- `Hindman.finite_expPatternOneFin`, `Hindman.finite_expPatternTwoFin`,
  `Hindman.two_le_of_mem_expPatternOneFin`, `Hindman.two_le_of_mem_expPatternTwoFin`.
- `Hindman.expPatternOneFin_snoc`, `Hindman.expPatternTwoFin_snoc`,
  `Hindman.expPatternOne_eq_iUnion_fin`, `Hindman.expPatternTwo_eq_iUnion_fin`.
- `Set.IsInjMulIPStar.isIPStar_pow_right`, `Set.IsMulIPStar.isIPStar_pow_right`,
  `Set.not_isIPStar_pow_right_one_compl_singleton_one`,
  `Set.IsInjMulIPStar.preimage_pow_left`, `Set.IsMulIPStar.preimage_pow_left`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2310.18873v1`):
- Definition 1.2 (lines 185–194): `Hindman.expPatternOneFin`, `Hindman.expPatternTwoFin`,
  `Hindman.expPatternOne`, `Hindman.expPatternTwo`.
- Lines 239–240 and 259–264 (power-map and Sisto base-exponent pullbacks):
  `Set.IsInjMulIPStar.preimage_pow_left`, `Set.IsMulIPStar.preimage_pow_left`,
  `Set.IsInjMulIPStar.isIPStar_pow_right`, `Set.IsMulIPStar.isIPStar_pow_right`.
- Lines 270–279 (`EXP₁` and `EXP₂` inductive prefix extension):
  `expPatternOneFin_snoc`, `expPatternTwoFin_snoc`,
  `expPatternOne_eq_iUnion_fin`, `expPatternTwo_eq_iUnion_fin`.
-/

@[expose] public section

open scoped Finset List

namespace Papers.arxiv_2310_18873

/-! ### 1. Exponential pattern sets `EXP₁` and `EXP₂` (Definition 1.2) -/

/-- Right-nested exponential tower $a_k^{a_{k-1}^{\iddots^{a_1}}}$ of a list of positive integers:
returns `1` on `[]`, `a` on `[a]`, and on a nonempty list `l ++ [a]` raises `a` to the tower of
`l`. -/
def expTowerList : List ℕ+ → ℕ+
  | [] => 1
  | [a] => a
  | a :: b :: rest =>
    have : (b :: rest).length < (a :: b :: rest).length := by simp
    ((a :: b :: rest).getLast (List.cons_ne_nil a _)) ^
      (expTowerList ((a :: b :: rest).dropLast) : ℕ)
termination_by l => l.length
decreasing_by
  rw [List.length_dropLast]
  simp

@[simp, grind =] theorem expTowerList_nil : expTowerList [] = 1 := by
  unfold expTowerList
  rfl

/-- `expTowerList` on the singleton list `[a]` evaluates to `a`. -/
@[simp, grind =] theorem expTowerList_singleton (a : ℕ+) : expTowerList [a] = a := by
  unfold expTowerList
  rfl

/-- Appending `a` at the right end of any nonempty list `l : List ℕ+` raises `a` to the exponent
`expTowerList l`, matching $x_{i_k}^{x_{i_{k-1}}^{\iddots^{x_{i_1}}}}$. -/
theorem expTowerList_concat {l : List ℕ+} (hl : l ≠ []) (a : ℕ+) :
    expTowerList (l ++ [a]) = a ^ (expTowerList l : ℕ) := by
  rcases l with _ | ⟨x, _ | ⟨y, ys⟩⟩
  · exact absurd rfl hl
  · simp [expTowerList]
  · simp only [List.cons_append]
    rw [expTowerList]
    have hlast : (x :: y :: (ys ++ [a])).getLast (List.cons_ne_nil x _) = a :=
      List.getLast_concat (l := x :: y :: ys)
    have hdrop : (x :: y :: (ys ++ [a])).dropLast = x :: y :: ys :=
      List.dropLast_concat (l₁ := x :: y :: ys)
    rw [hlast, hdrop]

/-- Concrete two-element evaluation `expTowerList [a, b] = b ^ (a : ℕ)`. -/
@[simp, grind =] theorem expTowerList_pair (a b : ℕ+) :
    expTowerList [a, b] = b ^ (a : ℕ) := by
  simpa using expTowerList_concat (List.cons_ne_nil a []) b

/-- If every entry of a nonempty list `l : List ℕ+` is at least `2`, then `2 ≤ expTowerList l`. -/
theorem two_le_expTowerList {l : List ℕ+} (hl : l ≠ []) (hge : ∀ x ∈ l, (2 : ℕ+) ≤ x) :
    (2 : ℕ+) ≤ expTowerList l := by
  induction l using List.reverseRecOn with
  | nil => exact absurd rfl hl
  | append_singleton init last _ =>
    rcases init with _ | ⟨u, us⟩
    · simpa using hge last (by simp)
    · rw [expTowerList_concat (List.cons_ne_nil u us) last]
      have hlast : 2 ≤ (last : ℕ) := hge last (by simp)
      have hexp_pos : 0 < (expTowerList (u :: us) : ℕ) := (expTowerList (u :: us)).pos
      change 2 ≤ ((last ^ (expTowerList (u :: us) : ℕ) : ℕ+) : ℕ)
      rw [PNat.pow_coe]
      exact le_trans hlast (Nat.le_self_pow hexp_pos.ne' (last : ℕ))

/-- Second exponential evaluation `expBaseProdList l`: for a nonempty list `[a_1, a_2, ..., a_k]`,
computes $a_1^{a_2 \cdots a_k}$ (with empty product `1` when `k = 1`, giving $a_1$). -/
def expBaseProdList : List ℕ+ → ℕ+
  | [] => 1
  | a :: rest => a ^ ((rest.prod : ℕ+) : ℕ)

@[simp, grind =] theorem expBaseProdList_nil : expBaseProdList [] = 1 := rfl

/-- `expBaseProdList` on `[a]` evaluates to `a`. -/
@[simp, grind =] theorem expBaseProdList_singleton (a : ℕ+) : expBaseProdList [a] = a := by
  simp [expBaseProdList]

/-- Concrete two-element evaluation `expBaseProdList [a, b] = a ^ (b : ℕ)`. -/
@[simp, grind =] theorem expBaseProdList_pair (a b : ℕ+) :
    expBaseProdList [a, b] = a ^ (b : ℕ) := by
  simp [expBaseProdList]

/-- Appending `a` at the right end of any nonempty list `l : List ℕ+` raises `expBaseProdList l`
to the power `(a : ℕ)`, matching $(x_{i_1}^{x_{i_2} \cdots x_{i_k}})^{x_{i_{k+1}}}$. -/
theorem expBaseProdList_concat {l : List ℕ+} (hl : l ≠ []) (a : ℕ+) :
    expBaseProdList (l ++ [a]) = (expBaseProdList l) ^ (a : ℕ) := by
  rcases l with _ | ⟨b, rest⟩
  · exact absurd rfl hl
  · simp only [List.cons_append, expBaseProdList, List.prod_append, List.prod_singleton]
    apply PNat.coe_inj.mp
    rw [PNat.pow_coe, PNat.pow_coe, PNat.pow_coe, PNat.mul_coe, pow_mul]

/-- If every entry of a nonempty list `l : List ℕ+` is at least `2`, then
`2 ≤ expBaseProdList l`. -/
theorem two_le_expBaseProdList {l : List ℕ+} (hl : l ≠ []) (hge : ∀ x ∈ l, (2 : ℕ+) ≤ x) :
    (2 : ℕ+) ≤ expBaseProdList l := by
  rcases l with _ | ⟨b, rest⟩
  · exact absurd rfl hl
  · simp only [expBaseProdList]
    have hb : 2 ≤ (b : ℕ) := hge b (by simp)
    change 2 ≤ ((b ^ (rest.prod : ℕ) : ℕ+) : ℕ)
    rw [PNat.pow_coe]
    exact le_trans hb (Nat.le_self_pow rest.prod.pos.ne' (b : ℕ))

/-- Bounded first exponential pattern set
$\mathrm{EXP}_1(\langle x_n \rangle_{n=1}^N) = \{x_{i_k}^{x_{i_{k-1}}^{\iddots^{x_{i_1}}}} :
0 \le i_1 < \dots < i_k < N,\; k \ge 1\}$ for `x : Fin N → ℕ+`. -/
def expPatternOneFin {N : ℕ} (x : Fin N → ℕ+) : Set ℕ+ :=
  {z : ℕ+ | ∃ H : Finset (Fin N), H.Nonempty ∧
    expTowerList ((H.sort (· ≤ ·)).map x) = z}

/-- Definitional equality for `Hindman.expPatternOneFin`. -/
theorem expPatternOneFin_def {N : ℕ} (x : Fin N → ℕ+) :
    expPatternOneFin x =
      {z : ℕ+ | ∃ H : Finset (Fin N), H.Nonempty ∧
        expTowerList ((H.sort (· ≤ ·)).map x) = z} := rfl

/-- Membership characterization for `Hindman.expPatternOneFin`. -/
@[simp, grind =] theorem mem_expPatternOneFin_iff {N : ℕ} {x : Fin N → ℕ+} {z : ℕ+} :
    z ∈ expPatternOneFin x ↔
      ∃ H : Finset (Fin N), H.Nonempty ∧ expTowerList ((H.sort (· ≤ ·)).map x) = z := Iff.rfl

/-- Bounded second exponential pattern set
$\mathrm{EXP}_2(\langle x_n \rangle_{n=1}^N) = \{x_{i_1}^{x_{i_2} \cdots x_{i_k}} :
0 \le i_1 < \dots < i_k < N,\; k \ge 1\}$ for `x : Fin N → ℕ+`. -/
def expPatternTwoFin {N : ℕ} (x : Fin N → ℕ+) : Set ℕ+ :=
  {z : ℕ+ | ∃ H : Finset (Fin N), H.Nonempty ∧
    expBaseProdList ((H.sort (· ≤ ·)).map x) = z}

/-- Definitional equality for `Hindman.expPatternTwoFin`. -/
theorem expPatternTwoFin_def {N : ℕ} (x : Fin N → ℕ+) :
    expPatternTwoFin x =
      {z : ℕ+ | ∃ H : Finset (Fin N), H.Nonempty ∧
        expBaseProdList ((H.sort (· ≤ ·)).map x) = z} := rfl

/-- Membership characterization for `Hindman.expPatternTwoFin`. -/
@[simp, grind =] theorem mem_expPatternTwoFin_iff {N : ℕ} {x : Fin N → ℕ+} {z : ℕ+} :
    z ∈ expPatternTwoFin x ↔
      ∃ H : Finset (Fin N), H.Nonempty ∧ expBaseProdList ((H.sort (· ≤ ·)).map x) = z := Iff.rfl

/-- Infinite first exponential pattern set
$\mathrm{EXP}_1(\langle x_n \rangle_{n=1}^\infty)$ for `x : Stream' ℕ+`. -/
def expPatternOne (x : Stream' ℕ+) : Set ℕ+ :=
  {z : ℕ+ | ∃ H : Finset ℕ, H.Nonempty ∧
    expTowerList ((H.sort (· ≤ ·)).map x.get) = z}

/-- Definitional equality for `Hindman.expPatternOne`. -/
theorem expPatternOne_def (x : Stream' ℕ+) :
    expPatternOne x =
      {z : ℕ+ | ∃ H : Finset ℕ, H.Nonempty ∧
        expTowerList ((H.sort (· ≤ ·)).map x.get) = z} := rfl

/-- Membership characterization for `Hindman.expPatternOne`. -/
@[simp, grind =] theorem mem_expPatternOne_iff {x : Stream' ℕ+} {z : ℕ+} :
    z ∈ expPatternOne x ↔
      ∃ H : Finset ℕ, H.Nonempty ∧ expTowerList ((H.sort (· ≤ ·)).map x.get) = z := Iff.rfl

/-- Infinite second exponential pattern set
$\mathrm{EXP}_2(\langle x_n \rangle_{n=1}^\infty)$ for `x : Stream' ℕ+`. -/
def expPatternTwo (x : Stream' ℕ+) : Set ℕ+ :=
  {z : ℕ+ | ∃ H : Finset ℕ, H.Nonempty ∧
    expBaseProdList ((H.sort (· ≤ ·)).map x.get) = z}

/-- Definitional equality for `Hindman.expPatternTwo`. -/
theorem expPatternTwo_def (x : Stream' ℕ+) :
    expPatternTwo x =
      {z : ℕ+ | ∃ H : Finset ℕ, H.Nonempty ∧
        expBaseProdList ((H.sort (· ≤ ·)).map x.get) = z} := rfl

/-- Membership characterization for `Hindman.expPatternTwo`. -/
@[simp, grind =] theorem mem_expPatternTwo_iff {x : Stream' ℕ+} {z : ℕ+} :
    z ∈ expPatternTwo x ↔
      ∃ H : Finset ℕ, H.Nonempty ∧ expBaseProdList ((H.sort (· ≤ ·)).map x.get) = z := Iff.rfl

/-- Concrete minimum-index characterization of `expPatternTwo x`:
`z ∈ expPatternTwo x` iff `z = (x.get i₀) ^ (∏ j ∈ J, (x.get j : ℕ))` for some `i₀ : ℕ` and some
(possibly empty) finite set `J : Finset ℕ` with `∀ j ∈ J, i₀ < j`. -/
theorem mem_expPatternTwo_iff_exists_min_finset {x : Stream' ℕ+} {z : ℕ+} :
    z ∈ expPatternTwo x ↔
      ∃ (i₀ : ℕ) (J : Finset ℕ), (∀ j ∈ J, i₀ < j) ∧
        (x.get i₀) ^ (∏ j ∈ J, (x.get j : ℕ)) = z := by
  rw [mem_expPatternTwo_iff]
  constructor
  · rintro ⟨H, hHne, rfl⟩
    let i₀ : ℕ := H.min' hHne
    let J : Finset ℕ := H.erase i₀
    have hi₀_mem : i₀ ∈ H := Finset.min'_mem H hHne
    have hgt : ∀ j ∈ J, i₀ < j := fun j hj ↦
      lt_of_le_of_ne (Finset.min'_le H j (Finset.mem_erase.mp hj).2)
        (Finset.mem_erase.mp hj).1.symm
    have hnot : i₀ ∉ J := Finset.notMem_erase i₀ H
    have hsort : H.sort (· ≤ ·) = i₀ :: J.sort (· ≤ ·) := by
      rw [← Finset.insert_erase hi₀_mem]
      exact Finset.sort_insert (· ≤ ·) (fun j hj ↦ (hgt j hj).le) hnot
    refine ⟨i₀, J, hgt, ?_⟩
    rw [hsort, List.map_cons, expBaseProdList]
    congr 1
    have h1 : (((J.sort (· ≤ ·)).map x.get).prod : ℕ) =
        (((J.sort (· ≤ ·)).map (fun j ↦ (x.get j : ℕ))).prod) := by
      induction J.sort (· ≤ ·) with
      | nil => rfl
      | cons a l ihl => simp [PNat.mul_coe, ihl]
    rw [h1, ← Multiset.prod_coe, ← Multiset.map_coe, Finset.sort_eq]
    rfl
  · rintro ⟨i₀, J, hgt, rfl⟩
    let H : Finset ℕ := insert i₀ J
    have hnot : i₀ ∉ J := fun h ↦ lt_irrefl i₀ (hgt i₀ h)
    have hsort : H.sort (· ≤ ·) = i₀ :: J.sort (· ≤ ·) :=
      Finset.sort_insert (· ≤ ·) (fun j hj ↦ (hgt j hj).le) hnot
    refine ⟨H, Finset.insert_nonempty i₀ J, ?_⟩
    rw [hsort, List.map_cons, expBaseProdList]
    congr 1
    have h1 : (((J.sort (· ≤ ·)).map x.get).prod : ℕ) =
        (((J.sort (· ≤ ·)).map (fun j ↦ (x.get j : ℕ))).prod) := by
      induction J.sort (· ≤ ·) with
      | nil => rfl
      | cons a l ihl => simp [PNat.mul_coe, ihl]
    rw [h1, ← Multiset.prod_coe, ← Multiset.map_coe, Finset.sort_eq]
    rfl

/-- Every `expPatternOneFin x` is a finite subset of `ℕ+`. -/
theorem finite_expPatternOneFin {N : ℕ} (x : Fin N → ℕ+) : (expPatternOneFin x).Finite := by
  have hsub : expPatternOneFin x ⊆
      (fun H : Finset (Fin N) ↦ expTowerList ((H.sort (· ≤ ·)).map x)) '' Set.univ := by
    rintro z ⟨H, -, rfl⟩
    exact ⟨H, Set.mem_univ H, rfl⟩
  exact (Set.finite_univ.image _).subset hsub

/-- Every `expPatternTwoFin x` is a finite subset of `ℕ+`. -/
theorem finite_expPatternTwoFin {N : ℕ} (x : Fin N → ℕ+) : (expPatternTwoFin x).Finite := by
  have hsub : expPatternTwoFin x ⊆
      (fun H : Finset (Fin N) ↦ expBaseProdList ((H.sort (· ≤ ·)).map x)) '' Set.univ := by
    rintro z ⟨H, -, rfl⟩
    exact ⟨H, Set.mem_univ H, rfl⟩
  exact (Set.finite_univ.image _).subset hsub

/-- If every entry of `x : Fin N → ℕ+` is at least `2`, then every element of `expPatternOneFin x`
is at least `2`. -/
theorem two_le_of_mem_expPatternOneFin {N : ℕ} {x : Fin N → ℕ+}
    (hx : ∀ i : Fin N, (2 : ℕ+) ≤ x i) {z : ℕ+} (hz : z ∈ expPatternOneFin x) :
    (2 : ℕ+) ≤ z := by
  obtain ⟨H, hHne, rfl⟩ := hz
  have hl_ne : (H.sort (· ≤ ·)).map x ≠ [] := by
    rw [ne_eq, List.map_eq_nil_iff]
    intro hnil
    obtain ⟨i, hi⟩ := hHne
    have : i ∈ H.sort (· ≤ ·) := (Finset.mem_sort (· ≤ ·)).mpr hi
    rw [hnil] at this
    exact List.not_mem_nil this
  refine two_le_expTowerList hl_ne fun y hy ↦ ?_
  obtain ⟨i, -, rfl⟩ := List.mem_map.mp hy
  exact hx i

/-- If every entry of `x : Fin N → ℕ+` is at least `2`, then every element of `expPatternTwoFin x`
is at least `2`. -/
theorem two_le_of_mem_expPatternTwoFin {N : ℕ} {x : Fin N → ℕ+}
    (hx : ∀ i : Fin N, (2 : ℕ+) ≤ x i) {z : ℕ+} (hz : z ∈ expPatternTwoFin x) :
    (2 : ℕ+) ≤ z := by
  obtain ⟨H, hHne, rfl⟩ := hz
  have hl_ne : (H.sort (· ≤ ·)).map x ≠ [] := by
    rw [ne_eq, List.map_eq_nil_iff]
    intro hnil
    obtain ⟨i, hi⟩ := hHne
    have : i ∈ H.sort (· ≤ ·) := (Finset.mem_sort (· ≤ ·)).mpr hi
    rw [hnil] at this
    exact List.not_mem_nil this
  refine two_le_expBaseProdList hl_ne fun y hy ↦ ?_
  obtain ⟨i, -, rfl⟩ := List.mem_map.mp hy
  exact hx i

private lemma sort_map_castSucc {N : ℕ} (H : Finset (Fin N)) :
    (H.map (Fin.castSuccEmb : Fin N ↪ Fin (N + 1))).sort (· ≤ ·) =
      (H.sort (· ≤ ·)).map Fin.castSucc :=
  (Finset.map_sort (s := H) (f := Fin.castSuccEmb) (r := (· ≤ ·)) (r' := (· ≤ ·))
    fun _ _ _ _ ↦ Fin.castSucc_le_castSucc_iff.symm).symm

private lemma sort_insert_last {N : ℕ} (H : Finset (Fin N)) :
    (insert (Fin.last N) (H.map Fin.castSuccEmb)).sort (· ≤ ·) =
      (H.sort (· ≤ ·)).map Fin.castSucc ++ [Fin.last N] := by
  have hnot : Fin.last N ∉ H.map Fin.castSuccEmb := by
    simp only [Finset.mem_map, Fin.coe_castSuccEmb, not_exists, not_and]
    intro i _
    exact ne_of_lt (Fin.castSucc_lt_last i)
  refine List.Perm.eq_of_pairwise' (Finset.pairwise_sort _ _) ?_ ?_
  · rw [List.pairwise_append]
    refine ⟨?_, List.pairwise_singleton _ _, ?_⟩
    · rw [← sort_map_castSucc]
      exact Finset.pairwise_sort _ _
    · intro u _ v hv
      rw [List.mem_singleton] at hv
      subst hv
      exact Fin.le_last u
  · calc (insert (Fin.last N) (H.map Fin.castSuccEmb)).sort (· ≤ ·)
        ~ (insert (Fin.last N) (H.map Fin.castSuccEmb)).toList := Finset.sort_perm_toList _ _
      _ ~ Fin.last N :: (H.map Fin.castSuccEmb).toList := by
          rw [← Multiset.coe_eq_coe, ← Multiset.cons_coe, Finset.coe_toList, Finset.coe_toList,
            Finset.insert_val_of_notMem hnot]
      _ ~ Fin.last N :: (H.sort (· ≤ ·)).map Fin.castSucc :=
          List.Perm.cons (Fin.last N)
            ((Finset.sort_perm_toList _ (· ≤ ·)).symm.trans (by rw [sort_map_castSucc]))
      _ ~ (H.sort (· ≤ ·)).map Fin.castSucc ++ [Fin.last N] :=
          (List.perm_append_singleton _ _).symm

private lemma finset_snoc_cases {N : ℕ} {K : Finset (Fin (N + 1))} (hKne : K.Nonempty) :
    K = {Fin.last N} ∨
      (∃ H : Finset (Fin N), H.Nonempty ∧ K = H.map Fin.castSuccEmb) ∨
      (∃ H : Finset (Fin N), H.Nonempty ∧ K = insert (Fin.last N) (H.map Fin.castSuccEmb)) := by
  let H : Finset (Fin N) := Finset.univ.filter fun i : Fin N ↦ i.castSucc ∈ K
  by_cases hlast : Fin.last N ∈ K
  · rcases H.eq_empty_or_nonempty with hH0 | hHne
    · left
      ext j
      simp only [Finset.mem_singleton]
      refine j.lastCases ?_ fun i ↦ ?_
      · simp [hlast]
      · constructor
        · intro hi
          have : i ∈ H := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩
          rw [hH0] at this
          exact False.elim (Finset.notMem_empty i this)
        · intro hi
          exact absurd hi (ne_of_lt (Fin.castSucc_lt_last i))
    · right; right
      refine ⟨H, hHne, ?_⟩
      ext j
      simp only [Finset.mem_insert, Finset.mem_map, Fin.coe_castSuccEmb, H,
        Finset.mem_filter, Finset.mem_univ, true_and]
      refine j.lastCases ?_ fun i ↦ ?_
      · simp [hlast]
      · simp [ne_of_lt (Fin.castSucc_lt_last i)]
  · right; left
    have hHne : H.Nonempty := by
      obtain ⟨j, hj⟩ := hKne
      revert hj
      refine j.lastCases ?_ fun i ↦ ?_
      · intro hj; exact absurd hj hlast
      · intro hj; exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hj⟩⟩
    refine ⟨H, hHne, ?_⟩
    ext j
    simp only [Finset.mem_map, Fin.coe_castSuccEmb, H, Finset.mem_filter,
      Finset.mem_univ, true_and]
    refine j.lastCases ?_ fun i ↦ ?_
    · simp [hlast]
    · simp

private lemma map_sort_ne_nil {N : ℕ} {H : Finset (Fin N)} (hHne : H.Nonempty) (x : Fin N → ℕ+) :
    (H.sort (· ≤ ·)).map x ≠ [] := by
  obtain ⟨i, hi⟩ := hHne
  intro hnil
  have hm := List.mem_map_of_mem (f := x) ((Finset.mem_sort (· ≤ ·)).mpr hi)
  rw [hnil] at hm
  exact List.not_mem_nil hm

/-- Right-extension (`Fin.snoc`) characterization of `expPatternOneFin`. -/
theorem expPatternOneFin_snoc {N : ℕ} (x : Fin N → ℕ+) (a : ℕ+) :
    expPatternOneFin (Fin.snoc (α := fun _ ↦ ℕ+) x a) =
      {a} ∪ expPatternOneFin x ∪ {w : ℕ+ | ∃ z ∈ expPatternOneFin x, w = a ^ (z : ℕ)} := by
  have hcomp : Fin.snoc (α := fun _ ↦ ℕ+) x a ∘ Fin.castSucc = x := by
    funext i; exact Fin.snoc_castSucc (α := fun _ ↦ ℕ+) a x i
  ext w
  simp only [mem_expPatternOneFin_iff, Set.mem_union, Set.mem_singleton_iff, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨K, hKne, rfl⟩
    rcases finset_snoc_cases hKne with rfl | ⟨H, hHne, rfl⟩ | ⟨H, hHne, rfl⟩
    · left; left
      simp [Fin.snoc_last]
    · left; right
      refine ⟨H, hHne, ?_⟩
      rw [sort_map_castSucc, List.map_map, hcomp]
    · right
      refine ⟨expTowerList ((H.sort (· ≤ ·)).map x), ⟨H, hHne, rfl⟩, ?_⟩
      rw [sort_insert_last, List.map_append, List.map_map, List.map_singleton, Fin.snoc_last,
        hcomp, expTowerList_concat (map_sort_ne_nil hHne x) a]
  · rintro ((rfl | ⟨H, hHne, rfl⟩) | ⟨z, ⟨H, hHne, rfl⟩, rfl⟩)
    · exact ⟨{Fin.last N}, Finset.singleton_nonempty _, by simp [Fin.snoc_last]⟩
    · refine ⟨H.map Fin.castSuccEmb, hHne.map, ?_⟩
      rw [sort_map_castSucc, List.map_map, hcomp]
    · refine ⟨insert (Fin.last N) (H.map Fin.castSuccEmb), Finset.insert_nonempty _ _, ?_⟩
      rw [sort_insert_last, List.map_append, List.map_map, List.map_singleton, Fin.snoc_last,
        hcomp, expTowerList_concat (map_sort_ne_nil hHne x) a]

/-- Right-extension (`Fin.snoc`) characterization of `expPatternTwoFin`. -/
theorem expPatternTwoFin_snoc {N : ℕ} (x : Fin N → ℕ+) (a : ℕ+) :
    expPatternTwoFin (Fin.snoc (α := fun _ ↦ ℕ+) x a) =
      {a} ∪ expPatternTwoFin x ∪ {w : ℕ+ | ∃ y ∈ expPatternTwoFin x, w = y ^ (a : ℕ)} := by
  have hcomp : Fin.snoc (α := fun _ ↦ ℕ+) x a ∘ Fin.castSucc = x := by
    funext i; exact Fin.snoc_castSucc (α := fun _ ↦ ℕ+) a x i
  ext w
  simp only [mem_expPatternTwoFin_iff, Set.mem_union, Set.mem_singleton_iff, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨K, hKne, rfl⟩
    rcases finset_snoc_cases hKne with rfl | ⟨H, hHne, rfl⟩ | ⟨H, hHne, rfl⟩
    · left; left
      simp [Fin.snoc_last]
    · left; right
      refine ⟨H, hHne, ?_⟩
      rw [sort_map_castSucc, List.map_map, hcomp]
    · right
      refine ⟨expBaseProdList ((H.sort (· ≤ ·)).map x), ⟨H, hHne, rfl⟩, ?_⟩
      rw [sort_insert_last, List.map_append, List.map_map, List.map_singleton, Fin.snoc_last,
        hcomp, expBaseProdList_concat (map_sort_ne_nil hHne x) a]
  · rintro ((rfl | ⟨H, hHne, rfl⟩) | ⟨y, ⟨H, hHne, rfl⟩, rfl⟩)
    · exact ⟨{Fin.last N}, Finset.singleton_nonempty _, by simp [Fin.snoc_last]⟩
    · refine ⟨H.map Fin.castSuccEmb, hHne.map, ?_⟩
      rw [sort_map_castSucc, List.map_map, hcomp]
    · refine ⟨insert (Fin.last N) (H.map Fin.castSuccEmb), Finset.insert_nonempty _ _, ?_⟩
      rw [sort_insert_last, List.map_append, List.map_map, List.map_singleton, Fin.snoc_last,
        hcomp, expBaseProdList_concat (map_sort_ne_nil hHne x) a]

private lemma sort_map_finVal {N : ℕ} (H : Finset (Fin N)) :
    (H.map ⟨Fin.val, Fin.val_injective⟩).sort (· ≤ ·) = (H.sort (· ≤ ·)).map Fin.val :=
  (Finset.map_sort (s := H) (f := ⟨Fin.val, Fin.val_injective⟩) (r := (· ≤ ·)) (r' := (· ≤ ·))
    fun _ _ _ _ ↦ Iff.rfl).symm

/-- Prefix-exhaustion identity
`expPatternOne x = ⋃ N, expPatternOneFin (fun i : Fin N ↦ x.get i)`. -/
theorem expPatternOne_eq_iUnion_fin (x : Stream' ℕ+) :
    expPatternOne x = ⋃ N : ℕ, expPatternOneFin (fun i : Fin N ↦ x.get i.1) := by
  ext z
  simp only [mem_expPatternOne_iff, Set.mem_iUnion, mem_expPatternOneFin_iff]
  constructor
  · rintro ⟨H, hHne, rfl⟩
    let N : ℕ := H.max' hHne + 1
    let K : Finset (Fin N) := Finset.univ.filter fun i : Fin N ↦ i.1 ∈ H
    have hKmap : K.map ⟨Fin.val, Fin.val_injective⟩ = H := by
      ext m
      simp only [Finset.mem_map, K, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨fun ⟨i, hi, hm⟩ ↦ hm ▸ hi, fun hm ↦
        ⟨⟨m, Nat.lt_succ_of_le (Finset.le_max' H m hm)⟩, hm, rfl⟩⟩
    have hKne : K.Nonempty := by
      obtain ⟨m, hm⟩ := hHne
      exact ⟨⟨m, Nat.lt_succ_of_le (Finset.le_max' H m hm)⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm⟩⟩
    refine ⟨N, K, hKne, ?_⟩
    rw [← hKmap, sort_map_finVal, List.map_map]
    rfl
  · rintro ⟨N, K, hKne, rfl⟩
    refine ⟨K.map ⟨Fin.val, Fin.val_injective⟩, hKne.map, ?_⟩
    rw [sort_map_finVal, List.map_map]
    rfl

/-- Prefix-exhaustion identity
`expPatternTwo x = ⋃ N, expPatternTwoFin (fun i : Fin N ↦ x.get i)`. -/
theorem expPatternTwo_eq_iUnion_fin (x : Stream' ℕ+) :
    expPatternTwo x = ⋃ N : ℕ, expPatternTwoFin (fun i : Fin N ↦ x.get i.1) := by
  ext z
  simp only [mem_expPatternTwo_iff, Set.mem_iUnion, mem_expPatternTwoFin_iff]
  constructor
  · rintro ⟨H, hHne, rfl⟩
    let N : ℕ := H.max' hHne + 1
    let K : Finset (Fin N) := Finset.univ.filter fun i : Fin N ↦ i.1 ∈ H
    have hKmap : K.map ⟨Fin.val, Fin.val_injective⟩ = H := by
      ext m
      simp only [Finset.mem_map, K, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨fun ⟨i, hi, hm⟩ ↦ hm ▸ hi, fun hm ↦
        ⟨⟨m, Nat.lt_succ_of_le (Finset.le_max' H m hm)⟩, hm, rfl⟩⟩
    have hKne : K.Nonempty := by
      obtain ⟨m, hm⟩ := hHne
      exact ⟨⟨m, Nat.lt_succ_of_le (Finset.le_max' H m hm)⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm⟩⟩
    refine ⟨N, K, hKne, ?_⟩
    rw [← hKmap, sort_map_finVal, List.map_map]
    rfl
  · rintro ⟨N, K, hKne, rfl⟩
    refine ⟨K.map ⟨Fin.val, Fin.val_injective⟩, hKne.map, ?_⟩
    rw [sort_map_finVal, List.map_map]
    rfl

/-! ### 2. Exponential pullbacks of `MIP*` sets (Sisto Lemma 13 and power-map pullback) -/

section Pullbacks

/-- Sisto's base-exponent pullback: if `A : Set ℕ+` is an injective-sequence multiplicative
`IP*`-set (`IsInjMulIPStar`) and `(2 : ℕ+) ≤ z`, then `{m : ℕ+ | z ^ (m : ℕ) ∈ A}` is an additive
`IP*`-set in `(ℕ+, +)`. -/
theorem IsInjMulIPStar.isIPStar_pow_right {A : Set ℕ+} (hA : A.IsInjMulIPStar) {z : ℕ+}
    (hz : (2 : ℕ+) ≤ z) : ({m : ℕ+ | z ^ (m : ℕ) ∈ A}).IsIPStar := by
  rintro B ⟨w, hw⟩
  let blockStart : ℕ → ℕ × ℕ :=
    Nat.rec (0, 1) fun _ prev ↦
      let s_prev := ∑ u ∈ Finset.range prev.2, (w.get (prev.1 + u) : ℕ)
      (prev.1 + prev.2, s_prev + 1)
  let H : ℕ → Finset ℕ := fun n ↦
    (Finset.range (blockStart n).2).map (addLeftEmbedding (blockStart n).1)
  have hlen_pos : ∀ n : ℕ, 0 < (blockStart n).2 := by
    intro n
    cases n with
    | zero => exact Nat.zero_lt_one
    | succ _ => exact Nat.succ_pos _
  have hH_ne : ∀ n : ℕ, (H n).Nonempty := fun n ↦
    Finset.Nonempty.map ⟨0, Finset.mem_range.mpr (hlen_pos n)⟩
  have hstart_mono :
      ∀ {i j : ℕ}, i < j → (blockStart i).1 + (blockStart i).2 ≤ (blockStart j).1 := by
    intro i j hij
    induction hij with
    | refl => exact le_rfl
    | @step m _ ih =>
      have hstep : (blockStart m).1 + (blockStart m).2 ≤ (blockStart (m + 1)).1 := le_rfl
      exact ih.trans (le_trans (Nat.le_add_right _ _) hstep)
  have hH_disj : Pairwise (fun i j ↦ Disjoint (H i) (H j)) := by
    intro i j hij
    wlog hlt : i < j generalizing i j
    · exact (this hij.symm (lt_of_le_of_ne (le_of_not_gt hlt) hij.symm)).symm
    rw [Finset.disjoint_left]
    intro t hti htj
    obtain ⟨u₁, hu₁, rfl⟩ := Finset.mem_map.mp hti
    obtain ⟨u₂, _, heq⟩ := Finset.mem_map.mp htj
    change (blockStart j).1 + u₂ = (blockStart i).1 + u₁ at heq
    have hu₁_lt : u₁ < (blockStart i).2 := Finset.mem_range.mp hu₁
    have hle := hstart_mono hlt
    omega
  let s : Stream' ℕ+ := fun n ↦
    ⟨∑ t ∈ H n, (w.get t : ℕ), by
      obtain ⟨t₀, ht₀⟩ := hH_ne n
      exact lt_of_lt_of_le (w.get t₀).pos
        (Finset.single_le_sum (f := fun t ↦ (w.get t : ℕ)) (fun _ _ ↦ Nat.zero_le _) ht₀)⟩
  have hs_sub : Hindman.IsSumSubsystem w s := ⟨H, hH_ne, hH_disj, fun _ ↦ rfl⟩
  have hs_coe : ∀ n : ℕ,
      (s.get n : ℕ) = ∑ u ∈ Finset.range (blockStart n).2, (w.get ((blockStart n).1 + u) : ℕ) := by
    intro n
    change ∑ t ∈ H n, (w.get t : ℕ) =
      ∑ u ∈ Finset.range (blockStart n).2, (w.get ((blockStart n).1 + u) : ℕ)
    dsimp only [H]
    rw [Finset.sum_map]
    rfl
  have hs_strict : StrictMono s := by
    refine strictMono_nat_of_lt_succ fun n ↦ ?_
    change (s.get n : ℕ) < (s.get (n + 1) : ℕ)
    have hge_len : (blockStart (n + 1)).2 ≤ (s.get (n + 1) : ℕ) := by
      rw [hs_coe (n + 1)]
      calc (blockStart (n + 1)).2
          = ∑ _u ∈ Finset.range (blockStart (n + 1)).2, 1 := by simp
        _ ≤ ∑ u ∈ Finset.range (blockStart (n + 1)).2, (w.get ((blockStart (n + 1)).1 + u) : ℕ) :=
            Finset.sum_le_sum fun u _ ↦ (w.get ((blockStart (n + 1)).1 + u)).pos
    have hlen_eq : (blockStart (n + 1)).2 = (s.get n : ℕ) + 1 := by
      rw [hs_coe n]
    omega
  let y : Stream' ℕ+ := fun n ↦ z ^ (s.get n : ℕ)
  have hy_inj : Function.Injective y := by
    have hy_strict : StrictMono y := by
      intro i j hij
      change ((z ^ (s.get i : ℕ) : ℕ+) : ℕ) < ((z ^ (s.get j : ℕ) : ℕ+) : ℕ)
      rw [PNat.pow_coe, PNat.pow_coe]
      exact Nat.pow_lt_pow_right hz (hs_strict hij)
    exact hy_strict.injective
  obtain ⟨q, hqA, hqFP⟩ := Set.isInjMulIPStar_iff_forall_inj_fp.mp hA y hy_inj
  obtain ⟨K, hKne, hKprod⟩ := Hindman.fp_pnat_iff_exists_finsetProd.mp hqFP
  have hKsum_pos : 0 < ∑ k ∈ K, (s.get k : ℕ) := by
    obtain ⟨k₀, hk₀⟩ := hKne
    exact lt_of_lt_of_le (s.get k₀).pos
      (Finset.single_le_sum (f := fun k ↦ (s.get k : ℕ)) (fun _ _ ↦ Nat.zero_le _) hk₀)
  let m : ℕ+ := ⟨∑ k ∈ K, (s.get k : ℕ), hKsum_pos⟩
  have hzm_eq : z ^ (m : ℕ) = q := by
    apply PNat.coe_inj.mp
    rw [PNat.pow_coe, ← hKprod]
    change (z : ℕ) ^ (∑ k ∈ K, (s.get k : ℕ)) = ∏ k ∈ K, ((z ^ (s.get k : ℕ) : ℕ+) : ℕ)
    rw [← Finset.prod_pow_eq_pow_sum]
    refine Finset.prod_congr rfl fun k _ ↦ ?_
    rw [PNat.pow_coe]
  have hm_FS_s : Hindman.FS s m := Hindman.fs_pnat_iff_exists_finsetSum.mpr ⟨K, hKne, rfl⟩
  have hm_FS_w : Hindman.FS w m := hs_sub.fs_subset hm_FS_s
  exact ⟨m, by simpa only [Set.mem_ofPred_eq, hzm_eq] using hqA, hw m hm_FS_w⟩

/-- Sharpness of `(2 : ℕ+) ≤ z` in `IsInjMulIPStar.isIPStar_pow_right`: for the injective-sequence
multiplicative `IP*`-set `({(1 : ℕ+)})ᶜ = ℕ+ \ {1}`, the base-`1` exponent pullback
`{m : ℕ+ | (1 : ℕ+) ^ (m : ℕ) ∈ ({(1 : ℕ+)})ᶜ}` is empty and hence not an additive `IP*`-set. -/
theorem not_isIPStar_pow_right_one_compl_singleton_one :
    (({(1 : ℕ+)})ᶜ : Set ℕ+).IsInjMulIPStar ∧
      ¬ ({m : ℕ+ | (1 : ℕ+) ^ (m : ℕ) ∈ (({(1 : ℕ+)})ᶜ : Set ℕ+)}).IsIPStar := by
  refine ⟨Set.isInjMulIPStar_compl_singleton_one, ?_⟩
  have hempty : {m : ℕ+ | (1 : ℕ+) ^ (m : ℕ) ∈ (({(1 : ℕ+)})ᶜ : Set ℕ+)} = ∅ := by
    ext m
    simp
  rw [hempty]
  intro hstar
  obtain ⟨x, hx, -⟩ := hstar Set.isIPSet_univ
  exact hx

/-- Unrestricted `IsMulIPStar` specialization of Sisto's base-exponent pullback: holds for every
`z : ℕ+` (including `z = 1`, since `1 ∈ A` when `A.IsMulIPStar`). -/
theorem IsMulIPStar.isIPStar_pow_right {A : Set ℕ+} (hA : A.IsMulIPStar) (z : ℕ+) :
    ({m : ℕ+ | z ^ (m : ℕ) ∈ A}).IsIPStar := by
  rcases lt_or_ge (z : ℕ) 2 with hz1 | hz2
  · have hz_eq : z = 1 := by
      apply PNat.coe_inj.mp
      change (z : ℕ) = 1
      have := z.pos
      omega
    subst hz_eq
    have h1 : (1 : ℕ+) ∈ A := (Set.isMulIPStar_pnat_iff_isInjMulIPStar.mp hA).2
    have huniv : {m : ℕ+ | (1 : ℕ+) ^ (m : ℕ) ∈ A} = Set.univ := by
      ext m
      simp [h1]
    rw [huniv]
    exact Set.isIPStar_univ
  · have hz2' : (2 : ℕ+) ≤ z := hz2
    exact IsInjMulIPStar.isIPStar_pow_right hA.isInjMulIPStar hz2'

/-- Power-map pullback of `IsInjMulIPStar`: if `A : Set ℕ+` is an injective-sequence multiplicative
`IP*`-set and `z : ℕ+`, then `{n : ℕ+ | n ^ (z : ℕ) ∈ A}` is an injective-sequence multiplicative
`IP*`-set. -/
theorem IsInjMulIPStar.preimage_pow_left {A : Set ℕ+} (hA : A.IsInjMulIPStar) (z : ℕ+) :
    ({n : ℕ+ | n ^ (z : ℕ) ∈ A}).IsInjMulIPStar := by
  rw [Set.isInjMulIPStar_iff_forall_inj_fp]
  intro x hinj
  let y : Stream' ℕ+ := fun k ↦ (x.get k) ^ (z : ℕ)
  have hy_inj : Function.Injective y := by
    intro i j hij
    have hnat : (x.get i : ℕ) ^ (z : ℕ) = (x.get j : ℕ) ^ (z : ℕ) := by
      have hval : (((x.get i) ^ (z : ℕ) : ℕ+) : ℕ) = (((x.get j) ^ (z : ℕ) : ℕ+) : ℕ) :=
        congrArg PNat.val hij
      simpa only [PNat.pow_coe] using hval
    have hx_eq : x.get i = x.get j :=
      PNat.coe_inj.mp ((Nat.pow_left_inj z.pos.ne').mp hnat)
    exact hinj hx_eq
  obtain ⟨q, hqA, hqFP⟩ := Set.isInjMulIPStar_iff_forall_inj_fp.mp hA y hy_inj
  obtain ⟨K, hKne, hKprod⟩ := Hindman.fp_pnat_iff_exists_finsetProd.mp hqFP
  have hprod_pos : 0 < ∏ k ∈ K, (x.get k : ℕ) :=
    Nat.pos_of_ne_zero (Finset.prod_ne_zero_iff.mpr fun k _ ↦ (x.get k).ne_zero)
  let n : ℕ+ := ⟨∏ k ∈ K, (x.get k : ℕ), hprod_pos⟩
  have hnz_eq : n ^ (z : ℕ) = q := by
    apply PNat.coe_inj.mp
    rw [PNat.pow_coe, ← hKprod]
    change (∏ k ∈ K, (x.get k : ℕ)) ^ (z : ℕ) = ∏ k ∈ K, (((x.get k) ^ (z : ℕ) : ℕ+) : ℕ)
    rw [← Finset.prod_pow]
    refine Finset.prod_congr rfl fun k _ ↦ ?_
    rw [PNat.pow_coe]
  exact ⟨n, by simpa only [Set.mem_ofPred_eq, hnz_eq] using hqA,
    Hindman.fp_pnat_iff_exists_finsetProd.mpr ⟨K, hKne, rfl⟩⟩

/-- Unrestricted `IsMulIPStar` specialization of `preimage_pow_left`: if `A : Set ℕ+` is a
multiplicative `IP*`-set and `z : ℕ+`, then `{n : ℕ+ | n ^ (z : ℕ) ∈ A}` is a multiplicative
`IP*`-set. -/
theorem IsMulIPStar.preimage_pow_left {A : Set ℕ+} (hA : A.IsMulIPStar) (z : ℕ+) :
    ({n : ℕ+ | n ^ (z : ℕ) ∈ A}).IsMulIPStar := by
  obtain ⟨hinj, h1⟩ := Set.isMulIPStar_pnat_iff_isInjMulIPStar.mp hA
  exact Set.isMulIPStar_pnat_iff_isInjMulIPStar.mpr
    ⟨IsInjMulIPStar.preimage_pow_left hinj z, by simpa using h1⟩

end Pullbacks

end Papers.arxiv_2310_18873
