module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mahdi Ebrahimi, "A hook formula for
   eigenvalues of k-point fixing graph", arXiv:2302.00929 (v1), https://arxiv.org/abs/2302.00929v1.
   Original paper copyright (c) 2023 Mahdi Ebrahimi, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode, Section 5). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   author or copyright holder is implied. See README.md.
-/

public import PaperLib.RepresentationTheory.Symmetric.TensorStandard
public import Papers.arxiv_2302_00929.SpectralBounds

/-!
# Closed-Form Eigenvalues for Hook Partitions and Intended-Domain Witnesses

This module formalizes Corollary (e) of Mahdi Ebrahimi, *A hook formula for
eigenvalues of $k$-point fixing graph* (`arXiv:2302.00929v1`,
`main.tex`, lines 122--125 and 291--313) on the canonical shared hook
partition carrier `Nat.Partition.hookPartition n (n - m)` representing $\lambda = (m, 1^{n - m})$,
together with concrete intended-domain non-vacuity checks on $\mathcal{F}(4, 1)$ and
$\mathcal{F}(5, 1)$, inside `namespace Papers.arxiv_2302_00929`.

All declarations in this module are proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main declarations

- `pointFixingEigenval_hookPartition`: closed-form alternating sum for $\eta_{(m, 1^{n - m})}(k)$
  when $1 \le m < n$ and $k < n$.
- `intended_domain_f41_and_f51_witness`: concrete non-degenerate spectral checks on
  $\mathcal{F}(4, 1)$ and $\mathcal{F}(5, 1)$.

## Source correspondence

- `main.tex`:
  - Corollary (e) (Section 1, lines 122--125; Section 3 proof, lines 291--313):
    `pointFixingEigenval_hookPartition`.

## Formalization Notes

None in Corollary (e).
-/

public section

namespace Papers.arxiv_2302_00929

open PaperLib SimpleGraph TauCeti
open scoped BigOperators Nat

/-! ### 1. Hook-Partition Eigenvalue Formula (Corollary (e)) -/

section HookPartitionFormula

private theorem hookRowLens_antitone (n m : ℕ) (hm1 : 1 ≤ m) :
    Antitone (fun i : Fin (n - m + 1) ↦ if (i : ℕ) = 0 then m else 1) := by
  intro i j hij
  dsimp only
  split_ifs with hj hi <;> omega

private def hookDiagram (n m : ℕ) (hm1 : 1 ≤ m) : YoungDiagram :=
  YoungDiagram.ofRowLensFin
    (fun i : Fin (n - m + 1) ↦ if (i : ℕ) = 0 then m else 1)
    (hookRowLens_antitone n m hm1)

private theorem rowLen_hookDiagram {n m : ℕ} (hm1 : 1 ≤ m) (i : ℕ) :
    (hookDiagram n m hm1).rowLen i =
      if i = 0 then m else if i < n - m + 1 then 1 else 0 := by
  unfold hookDiagram
  rcases lt_or_ge i (n - m + 1) with hi | hi
  · have h := YoungDiagram.rowLen_ofRowLensFin
      (fun r : Fin (n - m + 1) ↦ if (r : ℕ) = 0 then m else 1)
      (hookRowLens_antitone n m hm1) ⟨i, hi⟩
    dsimp only at h
    rw [h]
    split_ifs <;> omega
  · have h := YoungDiagram.rowLen_ofRowLensFin_eq_zero_of_le
      (fun r : Fin (n - m + 1) ↦ if (r : ℕ) = 0 then m else 1)
      (hookRowLens_antitone n m hm1) hi
    rw [h]
    split_ifs <;> omega

private theorem mem_hookDiagram {n m : ℕ} (hm1 : 1 ≤ m) {u : ℕ × ℕ} :
    u ∈ hookDiagram n m hm1 ↔ (u.1 = 0 ∧ u.2 < m) ∨ (u.1 < n - m + 1 ∧ u.2 = 0) := by
  rcases u with ⟨i, j⟩
  rw [YoungDiagram.mem_iff_lt_rowLen, rowLen_hookDiagram]
  dsimp only
  split_ifs with hi0 hilt <;> omega

private theorem notMem_one_one_hookDiagram {n m : ℕ} (hm1 : 1 ≤ m) :
    (1, 1) ∉ hookDiagram n m hm1 := by
  rw [mem_hookDiagram]; omega

private theorem card_hookDiagram {n m : ℕ} (hm1 : 1 ≤ m) (hmn : m ≤ n) :
    (hookDiagram n m hm1).card = n := by
  unfold hookDiagram
  rw [YoungDiagram.card_ofRowLensFin, Fin.sum_univ_succ]
  simp only [Fin.val_zero, ↓reduceIte, Fin.val_succ, Nat.succ_ne_zero, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
  omega

private theorem colLen_hookDiagram {n m : ℕ} (hm1 : 1 ≤ m) (j : ℕ) :
    (hookDiagram n m hm1).colLen j =
      if j = 0 then n - m + 1 else if j < m then 1 else 0 := by
  apply le_antisymm
  · by_contra hgt
    have hmem : ((hookDiagram n m hm1).colLen j - 1, j) ∈ hookDiagram n m hm1 :=
      YoungDiagram.mem_iff_lt_colLen.mpr (by omega)
    rw [mem_hookDiagram] at hmem
    dsimp only at hmem
    split_ifs at hgt <;> omega
  · split_ifs with hj0 hjm
    · subst hj0
      by_contra hlt
      have hnot : (n - m, 0) ∉ hookDiagram n m hm1 :=
        mt YoungDiagram.mem_iff_lt_colLen.mp (by omega)
      rw [mem_hookDiagram] at hnot; omega
    · by_contra hlt
      have hnot : (0, j) ∉ hookDiagram n m hm1 :=
        mt YoungDiagram.mem_iff_lt_colLen.mp (by omega)
      rw [mem_hookDiagram] at hnot; omega
    · exact Nat.zero_le _

private theorem hookLength_hookDiagram {n m : ℕ} (hm1 : 1 ≤ m) (hmn : m ≤ n) {i j : ℕ}
    (hu : (i, j) ∈ hookDiagram n m hm1) :
    (hookDiagram n m hm1).hookLength (i, j) =
      if i = 0 ∧ j = 0 then n else if i = 0 then m - j else n - m + 1 - i := by
  rw [YoungDiagram.hookLength_def, YoungDiagram.armLength_def, YoungDiagram.legLength_def,
    rowLen_hookDiagram, colLen_hookDiagram]
  rw [mem_hookDiagram] at hu
  dsimp only at hu ⊢
  split_ifs <;> omega

private def hookPartitionAux (n m : ℕ) (hm1 : 1 ≤ m) (hmn : m ≤ n) : n.Partition :=
  (hookDiagram n m hm1).toPartition (card_hookDiagram hm1 hmn)

private theorem ofPartition_hookPartitionAux {n m : ℕ} (hm1 : 1 ≤ m) (hmn : m ≤ n) :
    YoungDiagram.ofPartition (hookPartitionAux n m hm1 hmn) = hookDiagram n m hm1 := by
  have hcast : ∀ (μ : YoungDiagram) (k : ℕ) (hk : μ.card = k),
      YoungDiagram.ofPartition (μ.toPartition hk) = μ := by
    rintro μ _ rfl
    rw [toPartition_eq_shapePartition, ofPartition_shapePartition]
  exact hcast (hookDiagram n m hm1) n (card_hookDiagram hm1 hmn)

private theorem hookPartitionAux_eq_hookPartition {n m : ℕ} (hm1 : 1 ≤ m) (hmn : m ≤ n) :
    hookPartitionAux n m hm1 hmn = Nat.Partition.hookPartition n (n - m) := by
  apply YoungDiagram.ofPartition_injective
  rw [ofPartition_hookPartitionAux]
  have hlt : n - m < n := by omega
  refine SetLike.ext fun ⟨r, c⟩ ↦ ?_
  rw [YoungDiagram.mem_iff_lt_rowLen, YoungDiagram.mem_iff_lt_rowLen]
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · rw [rowLen_hookDiagram, Nat.Partition.rowLen_ofPartition_hookPartition_zero hlt]
    split_ifs <;> omega
  · rw [rowLen_hookDiagram, Nat.Partition.rowLen_ofPartition_hookPartition_of_pos hlt hr]
    split_ifs <;> omega

/-- Hook product over a subhook $\mu_s = (s, 1^{q - s})$ inside $\lambda = (m, 1^{n - m})$:
$$\prod_{u \in [\mu_s]} h_\lambda(u) = n \cdot \frac{(m - 1)!}{(m - s)!} \cdot
  \frac{(n - m)!}{(n - m - (q - s))!}.$$ -/
private theorem prod_hookLength_hookDiagram_on_subhook {n m q s : ℕ} (hm1 : 1 ≤ m) (hmn : m ≤ n)
    (hs1 : 1 ≤ s) (hsm : s ≤ m) (hqm : q - s ≤ n - m) :
    (∏ u ∈ (hookDiagram q s hs1).cells, (hookDiagram n m hm1).hookLength u) *
        ((m - s)! * (n - m - (q - s))!) =
      n * (m - 1)! * (n - m)! := by
  let armSet : Finset (ℕ × ℕ) := (Finset.range (s - 1)).image (fun j ↦ (0, j + 1))
  let legSet : Finset (ℕ × ℕ) := (Finset.range (q - s)).image (fun i ↦ (i + 1, 0))
  have hcells_eq : (hookDiagram q s hs1).cells = insert (0, 0) (armSet ∪ legSet) := by
    ext ⟨i, j⟩
    simp only [YoungDiagram.mem_cells, mem_hookDiagram, Finset.mem_insert, Finset.mem_union,
      armSet, legSet, Finset.mem_image, Finset.mem_range, Prod.ext_iff]
    constructor
    · rintro (⟨rfl, hj⟩ | ⟨hi, rfl⟩)
      · rcases Nat.eq_zero_or_pos j with rfl | hjpos
        · exact Or.inl ⟨rfl, rfl⟩
        · exact Or.inr (Or.inl ⟨j - 1, by omega, rfl, by omega⟩)
      · rcases Nat.eq_zero_or_pos i with rfl | hipos
        · exact Or.inl ⟨rfl, rfl⟩
        · exact Or.inr (Or.inr ⟨i - 1, by omega, by omega, rfl⟩)
    · rintro (⟨rfl, rfl⟩ | ⟨a, ha, rfl, rfl⟩ | ⟨a, ha, rfl, rfl⟩) <;> omega
  have h00_not : (0, 0) ∉ armSet ∪ legSet := by
    simp [armSet, legSet]
  have hdisj : Disjoint armSet legSet := by
    rw [Finset.disjoint_left]
    rintro _ ha hb
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨i, _, heq⟩ := Finset.mem_image.mp hb
    simp at heq
  have harm_prod : (∏ u ∈ armSet, (hookDiagram n m hm1).hookLength u) * (m - s)! =
      (m - 1)! := by
    rw [Finset.prod_image (fun a _ b _ h ↦ by simp only [Prod.mk.injEq] at h; omega)]
    have hcongr : ∏ j ∈ Finset.range (s - 1),
        (hookDiagram n m hm1).hookLength (0, j + 1) =
        ∏ j ∈ Finset.range (s - 1), (m - 1 - j) :=
      Finset.prod_congr rfl fun j hj ↦ by
        have hlt := Finset.mem_range.mp hj
        rw [hookLength_hookDiagram hm1 hmn (by rw [mem_hookDiagram]; omega)]
        rw [ite_eq_right (by omega), ite_eq_left rfl]
        omega
    rw [hcongr]
    have hind : ∀ r M : ℕ, r ≤ M → (∏ j ∈ Finset.range r, (M - j)) * (M - r)! = M ! := by
      intro r
      induction r with
      | zero => intro M _; simp
      | succ r ih =>
        intro M hrM
        rw [Finset.prod_range_succ, mul_assoc]
        have hfac : (M - r) * (M - (r + 1))! = (M - r)! := by
          have h1 : M - r = (M - (r + 1)) + 1 := by omega
          rw [h1, Nat.factorial_succ]
        rw [hfac]
        exact ih M (by omega)
    have hm_sub : m - 1 - (s - 1) = m - s := by omega
    simpa [hm_sub] using hind (s - 1) (m - 1) (by omega)
  have hleg_prod : (∏ u ∈ legSet, (hookDiagram n m hm1).hookLength u) *
      (n - m - (q - s))! = (n - m)! := by
    rw [Finset.prod_image (fun a _ b _ h ↦ by simp only [Prod.mk.injEq] at h; omega)]
    have hcongr : ∏ i ∈ Finset.range (q - s),
        (hookDiagram n m hm1).hookLength (i + 1, 0) =
        ∏ i ∈ Finset.range (q - s), (n - m - i) :=
      Finset.prod_congr rfl fun i hi ↦ by
        have hlt := Finset.mem_range.mp hi
        rw [hookLength_hookDiagram hm1 hmn (by rw [mem_hookDiagram]; omega)]
        rw [ite_eq_right (by omega), ite_eq_right (by omega)]
        omega
    rw [hcongr]
    have hind : ∀ r M : ℕ, r ≤ M → (∏ i ∈ Finset.range r, (M - i)) * (M - r)! = M ! := by
      intro r
      induction r with
      | zero => intro M _; simp
      | succ r ih =>
        intro M hrM
        rw [Finset.prod_range_succ, mul_assoc]
        have hfac : (M - r) * (M - (r + 1))! = (M - r)! := by
          have h1 : M - r = (M - (r + 1)) + 1 := by omega
          rw [h1, Nat.factorial_succ]
        rw [hfac]
        exact ih M (by omega)
    exact hind (q - s) (n - m) hqm
  have h00_val : (hookDiagram n m hm1).hookLength (0, 0) = n := by
    rw [hookLength_hookDiagram hm1 hmn (by rw [mem_hookDiagram]; omega)]
    simp
  rw [hcells_eq, Finset.prod_insert h00_not, Finset.prod_union hdisj, h00_val]
  calc
    (n * ((∏ u ∈ armSet, (hookDiagram n m hm1).hookLength u) *
        ∏ u ∈ legSet, (hookDiagram n m hm1).hookLength u)) *
        ((m - s)! * (n - m - (q - s))!)
      = n * (((∏ u ∈ armSet, (hookDiagram n m hm1).hookLength u) * (m - s)!) *
          ((∏ u ∈ legSet, (hookDiagram n m hm1).hookLength u) * (n - m - (q - s))!)) := by ring
    _ = n * (m - 1)! * (n - m)! := by rw [harm_prod, hleg_prod, mul_assoc]

/-- Self-hook product of a hook diagram $(s, 1^{q - s})$:
$$\prod_{u \in [\mu_s]} h_{\mu_s}(u) = q \cdot (s - 1)! \cdot (q - s)!.$$ -/
private theorem prod_hookLength_hookDiagram_self {q s : ℕ} (hs1 : 1 ≤ s) (hsq : s ≤ q) :
    ∏ u ∈ (hookDiagram q s hs1).cells, (hookDiagram q s hs1).hookLength u =
      q * (s - 1)! * (q - s)! := by
  have h := prod_hookLength_hookDiagram_on_subhook hs1 hsq hs1 le_rfl le_rfl
  simpa using h

private theorem neg_one_pow_sub_eq_mul {a b : ℕ} (h : b ≤ a) :
    (-1 : ℝ) ^ (a - b) = (-1 : ℝ) ^ a * (-1 : ℝ) ^ b := by
  have ha : a = (a - b) + b := (Nat.sub_add_cancel h).symm
  have hsq : (-1 : ℝ) ^ b * (-1 : ℝ) ^ b = 1 := by
    rw [← pow_add, ← two_mul, pow_mul]; norm_num
  calc
    (-1 : ℝ) ^ (a - b) = (-1 : ℝ) ^ (a - b) * ((-1 : ℝ) ^ b * (-1 : ℝ) ^ b) := by
      rw [hsq, mul_one]
    _ = ((-1 : ℝ) ^ (a - b) * (-1 : ℝ) ^ b) * (-1 : ℝ) ^ b := by ring
    _ = (-1 : ℝ) ^ a * (-1 : ℝ) ^ b := by rw [← pow_add, ← ha]

/-- Exact evaluation of the alternating horizontal-excited hook sum on a hook diagram
$\mu_s = (s, 1^{q - s})$ ($1 \le s \le q$):
$$\sum_{t = 0}^q (-1)^{q - t} \sum_{D \in \varepsilon(\mu_s / (t))} \prod_{u \in D} h_{\mu_s}(u)
  = (-1)^q \, \frac{q \cdot (-1)^s D_s - (q - s)}{s}.$$ -/
private theorem excited_altSum_hookDiagram {q s : ℕ} (hs1 : 1 ≤ s) (hsq : s ≤ q) :
    ∑ t ∈ Finset.range (q + 1),
        (-1 : ℝ) ^ (q - t) *
          ∑ D ∈ YoungDiagram.excitedDiagrams
              (YoungDiagram.horizontal t) (hookDiagram q s hs1),
            ∏ u ∈ D, ((hookDiagram q s hs1).hookLength u : ℝ) =
      (-1 : ℝ) ^ q *
        (((q : ℝ) * (-1 : ℝ) ^ s * (numDerangements s : ℝ) - ((q : ℝ) - (s : ℝ))) /
          (s : ℝ)) := by
  let μ := hookDiagram q s hs1
  have hsplit : ∑ t ∈ Finset.range (q + 1),
        (-1 : ℝ) ^ (q - t) *
          ∑ D ∈ YoungDiagram.excitedDiagrams (YoungDiagram.horizontal t) μ,
            ∏ u ∈ D, (μ.hookLength u : ℝ) =
      ∑ t ∈ Finset.range (s + 1),
        (-1 : ℝ) ^ (q - t) *
          ∑ D ∈ YoungDiagram.excitedDiagrams (YoungDiagram.horizontal t) μ,
            ∏ u ∈ D, (μ.hookLength u : ℝ) := by
    symm
    refine Finset.sum_subset (Finset.range_mono (by omega)) fun t _ hts ↦ ?_
    have hgt : s < t := by rw [Finset.mem_range] at hts; omega
    have hnot_le : ¬ YoungDiagram.horizontal t ≤ μ := fun hle ↦ by
      have hm : (0, s) ∈ μ := hle (YoungDiagram.mem_horizontal.mpr ⟨rfl, hgt⟩)
      rw [mem_hookDiagram] at hm; omega
    rw [excitedDiagrams_of_not_le hnot_le, Finset.sum_empty, mul_zero]
  rw [hsplit, Finset.sum_range_succ']
  have ht0 : (-1 : ℝ) ^ (q - 0) *
      ∑ D ∈ YoungDiagram.excitedDiagrams (YoungDiagram.horizontal 0) μ,
        ∏ u ∈ D, (μ.hookLength u : ℝ) = (-1 : ℝ) ^ q := by
    rw [YoungDiagram.horizontal_zero, YoungDiagram.excitedDiagrams_bot, Finset.sum_singleton,
      Finset.prod_empty, Nat.sub_zero, mul_one]
  rw [ht0]
  have hterm : ∀ r ∈ Finset.range s,
      (-1 : ℝ) ^ (q - (r + 1)) *
        ∑ D ∈ YoungDiagram.excitedDiagrams (YoungDiagram.horizontal (r + 1)) μ,
          ∏ u ∈ D, (μ.hookLength u : ℝ) =
      (-1 : ℝ) ^ q * ((s - 1)! : ℝ) * (q : ℝ) *
        ((-1 : ℝ) ^ (r + 1) / ((s - 1 - r)! : ℝ)) := by
    intro r hr
    have hlt : r < s := Finset.mem_range.mp hr
    have hle : YoungDiagram.horizontal (r + 1) ≤ μ := by
      intro ⟨i, j⟩ hij
      rw [YoungDiagram.mem_horizontal] at hij
      rw [mem_hookDiagram]; omega
    rw [excitedDiagrams_eq_singleton_of_notMem_one_one hle
        (notMem_one_one_hookDiagram hs1), Finset.sum_singleton]
    have hcells_h : (YoungDiagram.horizontal (r + 1)).cells =
        insert (0, 0) ((Finset.range r).image fun j ↦ (0, j + 1)) := by
      ext ⟨i, j⟩
      simp only [YoungDiagram.mem_cells, YoungDiagram.mem_horizontal, Finset.mem_insert,
        Finset.mem_image, Finset.mem_range, Prod.ext_iff]
      constructor
      · rintro ⟨rfl, hj⟩
        rcases Nat.eq_zero_or_pos j with rfl | hjpos
        · exact Or.inl ⟨rfl, rfl⟩
        · exact Or.inr ⟨j - 1, by omega, rfl, by omega⟩
      · rintro (⟨rfl, rfl⟩ | ⟨a, ha, rfl, rfl⟩) <;> omega
    have h00_not : (0, 0) ∉ (Finset.range r).image (fun j : ℕ ↦ (0, j + 1)) := by simp
    have hprod_h : (∏ u ∈ (YoungDiagram.horizontal (r + 1)).cells, (μ.hookLength u : ℝ)) =
        (q : ℝ) * ((s - 1)! : ℝ) / ((s - 1 - r)! : ℝ) := by
      rw [hcells_h, Finset.prod_insert h00_not, Finset.prod_image
        (fun a _ b _ h ↦ by simp only [Prod.mk.injEq] at h; omega)]
      have h00 : μ.hookLength (0, 0) = q := by
        rw [hookLength_hookDiagram hs1 hsq (by rw [mem_hookDiagram]; omega)]; simp
      have hcongr : ∏ j ∈ Finset.range r, (μ.hookLength (0, j + 1) : ℝ) =
          ∏ j ∈ Finset.range r, (((s - 1 - j : ℕ) : ℝ)) :=
        Finset.prod_congr rfl fun j hj ↦ by
          have hjr := Finset.mem_range.mp hj
          have hval : μ.hookLength (0, j + 1) = s - 1 - j := by
            rw [hookLength_hookDiagram hs1 hsq (by rw [mem_hookDiagram]; omega)]
            rw [ite_eq_right (by omega), ite_eq_left rfl]
            omega
          exact_mod_cast hval
      have hind : ∀ a M : ℕ, a ≤ M → (∏ j ∈ Finset.range a, (M - j)) * (M - a)! = M ! := by
        intro a
        induction a with
        | zero => intro M _; simp
        | succ a ih =>
          intro M haM
          rw [Finset.prod_range_succ, mul_assoc]
          have hfac : (M - a) * (M - (a + 1))! = (M - a)! := by
            have h1 : M - a = (M - (a + 1)) + 1 := by omega
            rw [h1, Nat.factorial_succ]
          rw [hfac]
          exact ih M (by omega)
      have hnat := hind r (s - 1) (by omega)
      have hfac_ne : (((s - 1 - r)! : ℕ) : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (s - 1 - r).factorial_ne_zero
      rw [h00, hcongr, ← Nat.cast_prod, eq_div_iff hfac_ne, mul_assoc]
      exact_mod_cast congrArg (q * ·) hnat
    rw [hprod_h, neg_one_pow_sub_eq_mul (by omega : r + 1 ≤ q)]
    ring
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
  have hreidx : ∑ r ∈ Finset.range s, ((-1 : ℝ) ^ (r + 1) / ((s - 1 - r)! : ℝ)) =
      (-1 : ℝ) ^ s * (∑ j ∈ Finset.range (s + 1), (-1 : ℝ) ^ j / (j ! : ℝ)) - 1 / (s ! : ℝ) := by
    have hbij : ∑ r ∈ Finset.range s, ((-1 : ℝ) ^ (r + 1) / ((s - 1 - r)! : ℝ)) =
        ∑ j ∈ Finset.range s, ((-1 : ℝ) ^ (s - j) / (j ! : ℝ)) := by
      refine Finset.sum_bij (fun r _ ↦ s - 1 - r)
        (fun r hr ↦ by rw [Finset.mem_range] at hr ⊢; omega)
        (fun r₁ hr₁ r₂ hr₂ heq ↦ by rw [Finset.mem_range] at hr₁ hr₂; omega)
        (fun j hj ↦ ⟨s - 1 - j, by rw [Finset.mem_range] at hj ⊢; omega,
          by rw [Finset.mem_range] at hj; omega⟩)
        (fun r hr ↦ by
          rw [Finset.mem_range] at hr
          have hsj : s - (s - 1 - r) = r + 1 := by omega
          rw [hsj])
    have hpow : ∀ j ∈ Finset.range s,
        ((-1 : ℝ) ^ (s - j) / (j ! : ℝ)) = (-1 : ℝ) ^ s * ((-1 : ℝ) ^ j / (j ! : ℝ)) := by
      intro j hj
      have hlt := Finset.mem_range.mp hj
      rw [neg_one_pow_sub_eq_mul hlt.le, mul_div_assoc]
    have hsq_s : (-1 : ℝ) ^ s * (-1 : ℝ) ^ s = 1 := by
      rw [← pow_add, ← two_mul, pow_mul]; norm_num
    rw [hbij, Finset.sum_congr rfl hpow, ← Finset.mul_sum, Finset.sum_range_succ (n := s),
      mul_add, ← mul_div_assoc, hsq_s]
    ring
  have hder := Nat.numDerangements_eq_factorial_mul_altSum_real s
  have hs_ne : (s : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hsfac : (s ! : ℝ) = (s : ℝ) * ((s - 1)! : ℝ) := by
    have hnat : s ! = s * (s - 1)! := by
      conv_lhs => rw [show s = s - 1 + 1 by omega]
      rw [Nat.factorial_succ, show s - 1 + 1 = s by omega]
    exact_mod_cast hnat
  have hsfac_ne : ((s ! : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr s.factorial_ne_zero
  have halt_eq : ∑ j ∈ Finset.range (s + 1), (-1 : ℝ) ^ j / (j ! : ℝ) =
      (numDerangements s : ℝ) / (s ! : ℝ) := by
    rw [eq_div_iff hsfac_ne, mul_comm]; exact hder.symm
  rw [hreidx, halt_eq, hsfac]
  have hs1_ne : (((s - 1)! : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (s - 1).factorial_ne_zero
  field_simp [hs_ne, hs1_ne]
  ring

/-- Classification of subpartitions of a hook diagram $(m, 1^{n - m})$: for $1 \le q \le n$ and
$\mu \vdash q$, $\mu \subseteq \mathrm{hookDiagram}\, n\, m$ iff
$\mu = \mathrm{hookPartitionAux}\, q\, s$ for a unique
$s \in [\max(1, m - (n - q)), \min(m, q)]$. -/
private theorem mem_subPartitions_hookDiagram_iff {n m q : ℕ} (hm1 : 1 ≤ m) (hmn : m ≤ n)
    (hq1 : 1 ≤ q) (hqn : q ≤ n) (μ : q.Partition) :
    YoungDiagram.ofPartition μ ≤ hookDiagram n m hm1 ↔
      ∃ s ∈ Finset.Icc (max 1 (m - (n - q))) (min m q),
        ∃ hs1 : 1 ≤ s, ∃ hsq : s ≤ q, μ = hookPartitionAux q s hs1 hsq := by
  refine ⟨fun hle ↦ ?_, ?_⟩
  · let D := YoungDiagram.ofPartition μ
    have hDcard : D.card = q := YoungDiagram.card_ofPartition μ
    have h00 : (0, 0) ∈ D := by
      by_contra hnot
      have hr0 : D.rowLen 0 = 0 := by
        have := mt YoungDiagram.mem_iff_lt_rowLen.mpr hnot; omega
      have hempty : D.cells = ∅ := by
        ext ⟨i, j⟩
        simp only [YoungDiagram.mem_cells, Finset.notMem_empty, iff_false]
        intro hm
        have h0j : (0, j) ∈ D := D.up_left_mem (Nat.zero_le _) le_rfl hm
        have := YoungDiagram.mem_iff_lt_rowLen.mp h0j; omega
      have h0 : D.card = 0 := by change D.cells.card = 0; rw [hempty]; rfl
      omega
    set s := D.rowLen 0
    have hs1 : 1 ≤ s := YoungDiagram.mem_iff_lt_rowLen.mp h00
    have hsm : s ≤ m := by
      have hm0 : (0, s - 1) ∈ D := YoungDiagram.mem_iff_lt_rowLen.mpr (by omega)
      have hm_hook := (mem_hookDiagram hm1).mp (hle hm0)
      omega
    have h11_not : (1, 1) ∉ D := fun hm ↦ notMem_one_one_hookDiagram hm1 (hle hm)
    have hsq : s ≤ q := by
      have hsub_row : (Finset.range s).image (fun j ↦ (0, j)) ⊆ D.cells := by
        intro x hx
        obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hx
        exact (YoungDiagram.mem_cells _).mpr
          (YoungDiagram.mem_iff_lt_rowLen.mpr (Finset.mem_range.mp hj))
      have hcard_le := Finset.card_le_card hsub_row
      rw [Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj h).2)] at hcard_le
      rw [Finset.card_range] at hcard_le
      change s ≤ D.card at hcard_le
      omega
    set L := D.colLen 0
    have hL1 : 1 ≤ L := YoungDiagram.mem_iff_lt_colLen.mp h00
    have hLn : L ≤ n - m + 1 := by
      have hmL : (L - 1, 0) ∈ D := YoungDiagram.mem_iff_lt_colLen.mpr (by omega)
      have hm_hook := (mem_hookDiagram hm1).mp (hle hmL)
      omega
    have hD_cells : D.cells =
        insert (0, 0) (((Finset.range (s - 1)).image fun j ↦ (0, j + 1)) ∪
          ((Finset.range (L - 1)).image fun i ↦ (i + 1, 0))) := by
      ext ⟨i, j⟩
      simp only [YoungDiagram.mem_cells, Finset.mem_insert, Finset.mem_union,
        Finset.mem_image, Finset.mem_range, Prod.ext_iff]
      constructor
      · intro hm
        rcases Nat.eq_zero_or_pos i with rfl | hipos
        · rcases Nat.eq_zero_or_pos j with rfl | hjpos
          · exact Or.inl ⟨rfl, rfl⟩
          · have hjs : j < s := YoungDiagram.mem_iff_lt_rowLen.mp hm
            exact Or.inr (Or.inl ⟨j - 1, by omega, rfl, by omega⟩)
        · rcases Nat.eq_zero_or_pos j with rfl | hjpos
          · have hiL : i < L := YoungDiagram.mem_iff_lt_colLen.mp hm
            exact Or.inr (Or.inr ⟨i - 1, by omega, by omega, rfl⟩)
          · exfalso
            exact h11_not (D.up_left_mem hipos hjpos hm)
      · rintro (⟨rfl, rfl⟩ | ⟨a, ha, rfl, rfl⟩ | ⟨a, ha, rfl, rfl⟩)
        · exact h00
        · exact YoungDiagram.mem_iff_lt_rowLen.mpr (by omega)
        · exact YoungDiagram.mem_iff_lt_colLen.mpr (by omega)
    have hD_card_eq : D.card = 1 + ((s - 1) + (L - 1)) := by
      change D.cells.card = _
      rw [hD_cells, Finset.card_insert_of_notMem (by simp),
        Finset.card_union_of_disjoint (by
          rw [Finset.disjoint_left]
          rintro _ ha hb
          obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp ha
          obtain ⟨_, _, heq⟩ := Finset.mem_image.mp hb
          simp at heq),
        Finset.card_image_of_injective _ (fun _ _ h ↦ by simp only [Prod.mk.injEq] at h; omega),
        Finset.card_image_of_injective _ (fun _ _ h ↦ by simp only [Prod.mk.injEq] at h; omega),
        Finset.card_range, Finset.card_range]
      omega
    have hL_eq : L = q - s + 1 := by omega
    have hD_eq : D = hookDiagram q s hs1 := by
      refine SetLike.ext fun ⟨i, j⟩ ↦ ?_
      rw [← YoungDiagram.mem_cells, hD_cells, mem_hookDiagram]
      simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_image, Finset.mem_range,
        Prod.ext_iff]
      constructor
      · rintro (⟨rfl, rfl⟩ | ⟨a, ha, rfl, rfl⟩ | ⟨a, ha, rfl, rfl⟩) <;> omega
      · rintro (⟨rfl, hj⟩ | ⟨hi, rfl⟩)
        · rcases Nat.eq_zero_or_pos j with rfl | hjpos
          · exact Or.inl ⟨rfl, rfl⟩
          · exact Or.inr (Or.inl ⟨j - 1, by omega, rfl, by omega⟩)
        · rcases Nat.eq_zero_or_pos i with rfl | hipos
          · exact Or.inl ⟨rfl, rfl⟩
          · exact Or.inr (Or.inr ⟨i - 1, by omega, by omega, rfl⟩)
    refine ⟨s, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hs1, hsq,
      YoungDiagram.ofPartition_injective ?_⟩
    rw [ofPartition_hookPartitionAux, ← hD_eq]
  · rintro ⟨s, hs, hs1, hsq, rfl⟩
    rw [Finset.mem_Icc] at hs
    rw [ofPartition_hookPartitionAux]
    intro ⟨i, j⟩ hu
    rw [mem_hookDiagram] at hu ⊢
    omega

/-- For a hook partition $\lambda = (m, 1^{n - m}) \vdash n$
(`Nat.Partition.hookPartition n (n - m)`) with $1 \le m < n$ and $k < n$,
$$\eta_\lambda(k) = \frac{(-1)^{n - k} \binom{n}{k}}{\binom{n - 1}{m - 1}}
  \sum_{s = \max(1, m - k)}^{\min(m, n - k)}
    \left((-1)^s |S(s, 0)| - \frac{n - k - s}{n - k}\right)
    \binom{n - k}{s} \binom{k}{m - s}.$$ -/
theorem pointFixingEigenval_hookPartition {n m k : ℕ} (hm1 : 1 ≤ m) (hmn : m < n) (hk : k < n) :
    pointFixingEigenval (Nat.Partition.hookPartition n (n - m)) k =
      (((-1 : ℝ) ^ (n - k) * (n.choose k : ℝ)) / ((n - 1).choose (m - 1) : ℝ)) *
        ∑ s ∈ Finset.Icc (max 1 (m - k)) (min m (n - k)),
          ((-1 : ℝ) ^ s * (s.rencontreNumber 0 : ℝ) -
              (((n : ℝ) - (k : ℝ) - (s : ℝ)) / ((n : ℝ) - (k : ℝ)))) *
            ((n - k).choose s : ℝ) * (k.choose (m - s) : ℝ) := by
  classical
  rw [← hookPartitionAux_eq_hookPartition hm1 hmn.le]
  set q := n - k with hq_def
  have hq1 : 1 ≤ q := by omega
  have hnk_sub : n - q = k := Nat.sub_sub_self hk.le
  rw [pointFixingEigenval_eq_excited_hook_formula hk.le (hookPartitionAux n m hm1 hmn.le),
    ofPartition_hookPartitionAux]
  have hbij :
      ∑ μ ∈ Finset.univ.filter (fun μ : q.Partition ↦
          YoungDiagram.ofPartition μ ≤ hookDiagram n m hm1),
        ((∑ t ∈ Finset.range (q + 1),
            (-1 : ℝ) ^ (q - t) *
              ∑ D ∈ YoungDiagram.excitedDiagrams
                  (YoungDiagram.horizontal t) (YoungDiagram.ofPartition μ),
                ∏ u ∈ D, ((YoungDiagram.ofPartition μ).hookLength u : ℝ)) /
          ∏ u ∈ (YoungDiagram.ofPartition μ).cells,
            ((YoungDiagram.ofPartition μ).hookLength u : ℝ)) *
          ∑ E ∈ YoungDiagram.excitedDiagrams
              (YoungDiagram.ofPartition μ) (hookDiagram n m hm1),
            ∏ u ∈ E, ((hookDiagram n m hm1).hookLength u : ℝ) =
      ∑ s ∈ (Finset.Icc (max 1 (m - k)) (min m q)).attach,
        let hs1 : 1 ≤ s.1 := by have := (Finset.mem_Icc.mp s.2).1; omega
        let μs := hookDiagram q s.1 hs1
        ((∑ t ∈ Finset.range (q + 1),
            (-1 : ℝ) ^ (q - t) *
              ∑ D ∈ YoungDiagram.excitedDiagrams (YoungDiagram.horizontal t) μs,
                ∏ u ∈ D, (μs.hookLength u : ℝ)) /
          ∏ u ∈ μs.cells, (μs.hookLength u : ℝ)) *
          ∏ u ∈ μs.cells, ((hookDiagram n m hm1).hookLength u : ℝ) := by
    refine (Finset.sum_bij
      (fun s _ ↦ hookPartitionAux q s.1
        (by have := (Finset.mem_Icc.mp s.2).1; omega)
        (by have := (Finset.mem_Icc.mp s.2).2; omega))
      (fun s _ ↦ ?_) (fun s₁ _ s₂ _ heq ↦ ?_) (fun μ hμ ↦ ?_) (fun s _ ↦ ?_)).symm
    · rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      rw [mem_subPartitions_hookDiagram_iff hm1 hmn.le hq1 (Nat.sub_le n k), hnk_sub]
      exact ⟨s.1, s.2, _, _, rfl⟩
    · have hdiag := congrArg (fun p : q.Partition ↦ (YoungDiagram.ofPartition p).rowLen 0) heq
      simp only [ofPartition_hookPartitionAux, rowLen_hookDiagram, ↓reduceIte] at hdiag
      exact Subtype.ext hdiag
    · obtain ⟨s, hs, hs1, hsq, rfl⟩ :=
        (mem_subPartitions_hookDiagram_iff hm1 hmn.le hq1 (Nat.sub_le n k) μ).mp
          (Finset.mem_filter.mp hμ).2
      rw [hnk_sub] at hs
      exact ⟨⟨s, hs⟩, Finset.mem_attach _ _, rfl⟩
    · dsimp only
      have hle : hookDiagram q s.1 (by have := (Finset.mem_Icc.mp s.2).1; omega) ≤
          hookDiagram n m hm1 := by
        have hs := Finset.mem_Icc.mp s.2
        intro ⟨i, j⟩ hu
        rw [mem_hookDiagram] at hu ⊢
        omega
      rw [ofPartition_hookPartitionAux,
        excitedDiagrams_eq_singleton_of_notMem_one_one hle
          (notMem_one_one_hookDiagram hm1),
        Finset.sum_singleton]
  rw [hbij]
  let f : ℕ → ℝ := fun s ↦
    (((-1 : ℝ) ^ q * (n.choose k : ℝ)) / ((n - 1).choose (m - 1) : ℝ)) *
      (((-1 : ℝ) ^ s * (s.rencontreNumber 0 : ℝ) -
          (((n : ℝ) - (k : ℝ) - (s : ℝ)) / ((n : ℝ) - (k : ℝ)))) *
        (q.choose s : ℝ) * (k.choose (m - s) : ℝ))
  have hterm_eq : ∀ s : {x // x ∈ Finset.Icc (max 1 (m - k)) (min m q)},
      (let hs1 : 1 ≤ s.1 := by have := (Finset.mem_Icc.mp s.2).1; omega
       let μs := hookDiagram q s.1 hs1
       ((∑ t ∈ Finset.range (q + 1),
           (-1 : ℝ) ^ (q - t) *
             ∑ D ∈ YoungDiagram.excitedDiagrams (YoungDiagram.horizontal t) μs,
               ∏ u ∈ D, (μs.hookLength u : ℝ)) /
         ∏ u ∈ μs.cells, (μs.hookLength u : ℝ)) *
         ∏ u ∈ μs.cells, ((hookDiagram n m hm1).hookLength u : ℝ)) = f s.1 := by
    intro ⟨s, hs_mem⟩
    dsimp only [f]
    obtain ⟨hs_lo, hs_hi⟩ := Finset.mem_Icc.mp hs_mem
    have hs1 : 1 ≤ s := by omega
    have hsq : s ≤ q := by omega
    have hsm : s ≤ m := by omega
    have hms_k : m - s ≤ k := by omega
    have hqm : q - s ≤ n - m := by omega
    have hsub_km : n - m - (q - s) = k - (m - s) := by omega
    have hself := congrArg (Nat.cast (R := ℝ)) (prod_hookLength_hookDiagram_self hs1 hsq)
    push_cast at hself
    have hon := congrArg (Nat.cast (R := ℝ))
      (prod_hookLength_hookDiagram_on_subhook hm1 hmn.le hs1 hsm hqm)
    rw [hsub_km] at hon
    push_cast at hon
    have halt := excited_altSum_hookDiagram hs1 hsq
    have hch_nk : (n.choose k : ℝ) * (k ! : ℝ) * (q ! : ℝ) = (n ! : ℝ) := by
      exact_mod_cast Nat.choose_mul_factorial_mul_factorial hk.le
    have hch_nm : ((n - 1).choose (m - 1) : ℝ) * ((m - 1)! : ℝ) * ((n - m)! : ℝ) =
        ((n - 1)! : ℝ) := by
      have hsub1 : n - 1 - (m - 1) = n - m := by omega
      have h := Nat.choose_mul_factorial_mul_factorial (n := n - 1) (k := m - 1) (by omega)
      rw [hsub1] at h
      exact_mod_cast h
    have hch_qs : (q.choose s : ℝ) * (s ! : ℝ) * ((q - s)! : ℝ) = (q ! : ℝ) := by
      exact_mod_cast Nat.choose_mul_factorial_mul_factorial hsq
    have hch_km : (k.choose (m - s) : ℝ) * ((m - s)! : ℝ) * ((k - (m - s))! : ℝ) = (k ! : ℝ) := by
      exact_mod_cast Nat.choose_mul_factorial_mul_factorial hms_k
    have hn_fac : (n ! : ℝ) = (n : ℝ) * ((n - 1)! : ℝ) := by
      have hnat : n ! = n * (n - 1)! := by
        conv_lhs => rw [show n = n - 1 + 1 by omega]
        rw [Nat.factorial_succ, show n - 1 + 1 = n by omega]
      exact_mod_cast hnat
    have hs_fac : (s ! : ℝ) = (s : ℝ) * ((s - 1)! : ℝ) := by
      have hnat : s ! = s * (s - 1)! := by
        conv_lhs => rw [show s = s - 1 + 1 by omega]
        rw [Nat.factorial_succ, show s - 1 + 1 = s by omega]
      exact_mod_cast hnat
    have hq_real : (q : ℝ) = (n : ℝ) - (k : ℝ) := by
      rw [hq_def, Nat.cast_sub hk.le]
    have hq_ne : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hs_ne : (s : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hs1_ne : (((s - 1)! : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (s - 1).factorial_ne_zero
    have hqs_ne : (((q - s)! : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (q - s).factorial_ne_zero
    have hms_ne : (((m - s)! : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (m - s).factorial_ne_zero
    have hkms_ne : (((k - (m - s))! : ℕ) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (k - (m - s)).factorial_ne_zero
    have hnm_ch_ne : (((n - 1).choose (m - 1) : ℕ) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
    have hon_div :
        (∏ u ∈ (hookDiagram q s hs1).cells,
          ((hookDiagram n m hm1).hookLength u : ℝ)) =
        ((n : ℝ) * ((m - 1)! : ℝ) * ((n - m)! : ℝ)) /
          (((m - s)! : ℝ) * ((k - (m - s))! : ℝ)) := by
      rw [eq_div_iff (mul_ne_zero hms_ne hkms_ne)]
      exact hon
    rw [halt, hself, hon_div, Nat.rencontreNumber_zero]
    have hratio :
        ((1 : ℝ) / (s : ℝ)) * ((n : ℝ) * ((m - 1)! : ℝ) * ((n - m)! : ℝ)) /
          (((q : ℝ) * ((s - 1)! : ℝ) * ((q - s)! : ℝ)) *
            (((m - s)! : ℝ) * ((k - (m - s))! : ℝ))) =
        ((n.choose k : ℝ) / ((n - 1).choose (m - 1) : ℝ)) *
          ((q.choose s : ℝ) * (k.choose (m - s) : ℝ) / (q : ℝ)) := by
      have hnum_id :
          (n : ℝ) * ((m - 1)! : ℝ) * ((n - m)! : ℝ) * (((n - 1).choose (m - 1) : ℕ) : ℝ) =
          (n.choose k : ℝ) * (k.choose (m - s) : ℝ) * ((m - s)! : ℝ) * ((k - (m - s))! : ℝ) *
            (q.choose s : ℝ) * (s : ℝ) * ((s - 1)! : ℝ) * ((q - s)! : ℝ) := by
        calc
          (n : ℝ) * ((m - 1)! : ℝ) * ((n - m)! : ℝ) * (((n - 1).choose (m - 1) : ℕ) : ℝ)
            = (n : ℝ) * (((n - 1).choose (m - 1) : ℝ) * ((m - 1)! : ℝ) * ((n - m)! : ℝ)) := by
              ring
          _ = (n : ℝ) * ((n - 1)! : ℝ) := by rw [hch_nm]
          _ = (n ! : ℝ) := hn_fac.symm
          _ = (n.choose k : ℝ) * (k ! : ℝ) * (q ! : ℝ) := hch_nk.symm
          _ = (n.choose k : ℝ) *
              ((k.choose (m - s) : ℝ) * ((m - s)! : ℝ) * ((k - (m - s))! : ℝ)) *
              ((q.choose s : ℝ) * ((s : ℝ) * ((s - 1)! : ℝ)) * ((q - s)! : ℝ)) := by
            rw [← hch_km, ← hch_qs, hs_fac]
          _ = _ := by ring
      field_simp [hq_ne, hs_ne, hs1_ne, hqs_ne, hms_ne, hkms_ne, hnm_ch_ne]
      linear_combination hnum_id
    calc
      (-1 : ℝ) ^ q *
          (((q : ℝ) * (-1 : ℝ) ^ s * (numDerangements s : ℝ) - ((q : ℝ) - (s : ℝ))) /
            (s : ℝ)) /
          ((q : ℝ) * ((s - 1)! : ℝ) * ((q - s)! : ℝ)) *
          ((n : ℝ) * ((m - 1)! : ℝ) * ((n - m)! : ℝ) /
            (((m - s)! : ℝ) * ((k - (m - s))! : ℝ)))
        = (-1 : ℝ) ^ q *
            ((q : ℝ) * (-1 : ℝ) ^ s * (numDerangements s : ℝ) - ((q : ℝ) - (s : ℝ))) *
            (((1 : ℝ) / (s : ℝ)) * ((n : ℝ) * ((m - 1)! : ℝ) * ((n - m)! : ℝ)) /
              (((q : ℝ) * ((s - 1)! : ℝ) * ((q - s)! : ℝ)) *
                (((m - s)! : ℝ) * ((k - (m - s))! : ℝ)))) := by ring
      _ = (-1 : ℝ) ^ q *
            ((q : ℝ) * (-1 : ℝ) ^ s * (numDerangements s : ℝ) - ((q : ℝ) - (s : ℝ))) *
            (((n.choose k : ℝ) / ((n - 1).choose (m - 1) : ℝ)) *
              ((q.choose s : ℝ) * (k.choose (m - s) : ℝ) / (q : ℝ))) := by
            rw [hratio]
      _ = (((-1 : ℝ) ^ q * (n.choose k : ℝ)) / ((n - 1).choose (m - 1) : ℝ)) *
            (((-1 : ℝ) ^ s * (numDerangements s : ℝ) -
                (((n : ℝ) - (k : ℝ) - (s : ℝ)) / ((n : ℝ) - (k : ℝ)))) *
              (q.choose s : ℝ) * (k.choose (m - s) : ℝ)) := by
            rw [← hq_real]
            field_simp [hq_ne, hnm_ch_ne]
  rw [Finset.sum_congr rfl fun s _ ↦ hterm_eq s,
    Finset.sum_attach (Finset.Icc (max 1 (m - k)) (min m q)) f]
  dsimp only [f]
  rw [← Finset.mul_sum]

end HookPartitionFormula

/-! ### 2. Intended-Domain Non-Vacuity Witnesses -/

section NonVacuityWitnesses

/-- Concrete intended-domain non-vacuity witness on $\mathcal{F}(4, 1)$ ($n = 4, k = 1,
k + 1 < n$) and $\mathcal{F}(5, 1)$ ($n = 5, k = 1, k + 1 < n$):
1. $\mathcal{F}(4, 1)$ is $8$-regular with eigenvalues in $[-4, 8]$, $\eta_{(4)}(1) = 8$, and
   repaired sign eigenvalue $\eta_{(1^4)}(1) = +8$ (since $n - k - 1 = 2$ is even).
2. $\mathcal{F}(5, 1)$ is $45$-regular with eigenvalues in $[-15, 45]$, $\eta_{(5)}(1) = 45$,
   $\eta_{(1^5)}(1) = -15$ (attaining the lower bound at $k = n - 4$), and hook eigenvalue
   $\eta_{(3, 1, 1)}(1) = -5$. -/
theorem intended_domain_f41_and_f51_witness :
    ((pointFixingGraph 4 1).IsRegularOfDegree 8 ∧
      pointFixingEigenval (Nat.Partition.indiscrete 4) 1 = 8 ∧
      pointFixingEigenval (TauCeti.Nat.Partition.ones 4) 1 = 8 ∧
      (∀ θ ∈ (pointFixingGraph 4 1).spectrumMultiset, θ ∈ Set.Icc (-4 : ℝ) 8)) ∧
    ((pointFixingGraph 5 1).IsRegularOfDegree 45 ∧
      pointFixingEigenval (Nat.Partition.indiscrete 5) 1 = 45 ∧
      pointFixingEigenval (TauCeti.Nat.Partition.ones 5) 1 = -15 ∧
      pointFixingEigenval (Nat.Partition.hookPartition 5 2) 1 = -5 ∧
      (∀ θ ∈ (pointFixingGraph 5 1).spectrumMultiset, θ ∈ Set.Icc (-15 : ℝ) 45)) := by
  have hr41 : (4 : ℕ).rencontreNumber 1 = 8 := by
    rw [Nat.rencontreNumber_eq_choose_mul_numDerangements]; decide
  have hr51 : (5 : ℕ).rencontreNumber 1 = 45 := by
    rw [Nat.rencontreNumber_eq_choose_mul_numDerangements]; decide
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩⟩
  · rw [← hr41]; exact isRegularOfDegree_pointFixingGraph (by decide)
  · rw [pointFixingEigenval_indiscrete, hr41]; norm_num
  · have h := pointFixingEigenval_ones (n := 4) (k := 1) (by decide); norm_num at h; exact h
  · intro θ hθ
    have hmem := mem_Icc_of_mem_spectrumMultiset_pointFixingGraph (n := 4) (k := 1) (by decide) hθ
    rw [hr41] at hmem; norm_num at hmem; exact hmem
  · rw [← hr51]; exact isRegularOfDegree_pointFixingGraph (by decide)
  · rw [pointFixingEigenval_indiscrete, hr51]; norm_num
  · have h := pointFixingEigenval_ones (n := 5) (k := 1) (by decide); norm_num at h; exact h
  · rw [show (2 : ℕ) = 5 - 3 from rfl,
      pointFixingEigenval_hookPartition (n := 5) (m := 3) (k := 1)
        (by decide) (by decide) (by decide)]
    have hIcc : Finset.Icc (max 1 (3 - 1)) (min 3 (5 - 1)) = {2, 3} := by decide
    have hd2 : (2 : ℕ).rencontreNumber 0 = 1 := by rw [Nat.rencontreNumber_zero]; decide
    have hd3 : (3 : ℕ).rencontreNumber 0 = 2 := by rw [Nat.rencontreNumber_zero]; decide
    rw [hIcc, Finset.sum_pair (by decide), hd2, hd3]
    norm_num [Nat.choose]
  · intro θ hθ
    have hmem := mem_Icc_of_mem_spectrumMultiset_pointFixingGraph (n := 5) (k := 1) (by decide) hθ
    rw [hr51] at hmem; norm_num at hmem; exact hmem

end NonVacuityWitnesses

end Papers.arxiv_2302_00929
