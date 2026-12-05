module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Masahiro Watanabe, "On the calculation of
   the ramified Siegel series", arXiv:2302.04429, https://arxiv.org/abs/2302.04429, DOI:
   https://doi.org/10.1007/s40993-026-00708-3. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2302_04429.GaussCombinatorics

/-!
# Explicit Combinatorial Formulas for Ramified Siegel Series

This module defines the explicit combinatorial right-hand sides appearing in Theorems 1.1, 1.2,
4.1, 4.2, and 5.1 and Proposition 5.1 of Masahiro Watanabe, *On the calculation of the ramified
Siegel series* (`arXiv:2302.04429`), and proves the exact specialization identities at $t = 0$ and
$t = n$, under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2302_04429.explicitSiegelZeroChi`: explicit combinatorial formula for
  $S_0(B, s)^\chi$ (Theorems 1.1 and 4.1).
- `Papers.arxiv_2302_04429.explicitSiegelZeroTriv`: explicit combinatorial formula for
  $S_0(B, s)^{\mathbf{1}}$ (Theorem 4.2).
- `Papers.arxiv_2302_04429.explicitSiegelSeriesChi`: explicit combinatorial formula for
  $S_t(B, s)^\chi$ ($0 \le t \le n$, Theorems 1.2 and 5.1).
- `Papers.arxiv_2302_04429.prop51CombinatorialSum`: the combinatorial sum of Proposition 5.1.
- `Papers.arxiv_2302_04429.explicitSiegelSeriesChi_zero`: specialization of
  `explicitSiegelSeriesChi` at $t = 0$ recovers `explicitSiegelZeroChi`.
- `Papers.arxiv_2302_04429.explicitSiegelSeriesChi_self`: specialization of
  `explicitSiegelSeriesChi` at $t = n$ recovers `prop51CombinatorialSum`.

## Source correspondence

- `main.tex` lines 214–249 (Theorems 1.1 and 1.2), lines 830–844
  (Theorem 4.1), lines 1098–1134 (Theorem 4.2), lines 1171–1193 (Theorem 5.1), and lines
  1405–1422 (Proposition 5.1).
-/

public section

namespace Papers.arxiv_2302_04429

open IsLocalRing IsNonarchimedeanLocalField TauCeti
open scoped ValuativeRel IsNonarchimedeanLocalField

variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

omit [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
/-- A non-dyadic local field has $(2 : F) \ne 0$. -/
theorem two_ne_zero_of_isUnit_int (h2u : IsUnit (2 : 𝒪[F])) : (2 : F) ≠ 0 := by
  intro h
  have h0 : (2 : 𝒪[F]) = 0 := Subtype.ext (by
    change (𝒪[F].subtype : 𝒪[F] →+* F) 2 = (𝒪[F].subtype : 𝒪[F] →+* F) 0
    rw [map_ofNat, map_zero]; exact h)
  exact h2u.ne_zero h0

/-- Explicit combinatorial right-hand side for $S_0(B, s)^\chi$ in Theorems 1.1 and 4.1. -/
noncomputable def explicitSiegelZeroChi (h2u : IsUnit (2 : 𝒪[F]))
    {ψ : AddChar F ℂ} (hψ : IsSmoothUnitaryAddChar ψ) (ϖ : Fˣ) {n : ℕ}
    (α : Fin n → 𝒪[F]ˣ) (e : Fin n → ℤ) (s : ℂ) : ℂ :=
  let q : ℕ := Nat.card 𝓀[F]
  weilConstant hψ (two_ne_zero_of_isUnit_int h2u) ϖ ^ n *
    ∑ σ ∈ involutionSet n,
      (1 - (q : ℂ)⁻¹) ^ twoCycleCount σ *
      ∑ L ∈ sigmaPartitions n σ,
        (q : ℂ) ^ (-((twoCycleCount σ + partitionInversion L + sigmaCrossing σ L : ℕ) : ℤ)) *
        ∑ ν ∈ nuIndexSet σ L L.length e,
          ∏ l : Fin L.length,
            let lam : ℤ := ∑ m ∈ Finset.univ.filter (· ≤ l), ν m
            chiNegOne h2u ϖ ^ (ν l * (tailCount L l.val : ℤ)) *
            (q : ℂ) ^ ((1 / 2 : ℂ) * (ν l : ℂ) * (tailCount L l.val : ℂ) *
                (2 * s - 1 - (tailCount L l.val : ℂ)) +
              (rhoTildeTwo σ (L.getD l.val ∅) e lam : ℂ) / 2) *
            ∏ i ∈ (L.getD l.val ∅).filter (fun i ↦ σ i = i),
              xiFactorChi q (chiUnit h2u ϖ) (chiNegOne h2u ϖ) α e i lam

/-- Explicit formula for `explicitSiegelZeroChi`. -/
theorem explicitSiegelZeroChi_def (h2u : IsUnit (2 : 𝒪[F]))
    {ψ : AddChar F ℂ} (hψ : IsSmoothUnitaryAddChar ψ) (ϖ : Fˣ) {n : ℕ}
    (α : Fin n → 𝒪[F]ˣ) (e : Fin n → ℤ) (s : ℂ) :
    explicitSiegelZeroChi h2u hψ ϖ α e s =
      let q : ℕ := Nat.card 𝓀[F]
      weilConstant hψ (two_ne_zero_of_isUnit_int h2u) ϖ ^ n *
        ∑ σ ∈ involutionSet n,
          (1 - (q : ℂ)⁻¹) ^ twoCycleCount σ *
          ∑ L ∈ sigmaPartitions n σ,
            (q : ℂ) ^ (-((twoCycleCount σ + partitionInversion L + sigmaCrossing σ L : ℕ) : ℤ)) *
            ∑ ν ∈ nuIndexSet σ L L.length e,
              ∏ l : Fin L.length,
                let lam : ℤ := ∑ m ∈ Finset.univ.filter (· ≤ l), ν m
                chiNegOne h2u ϖ ^ (ν l * (tailCount L l.val : ℤ)) *
                (q : ℂ) ^ ((1 / 2 : ℂ) * (ν l : ℂ) * (tailCount L l.val : ℂ) *
                    (2 * s - 1 - (tailCount L l.val : ℂ)) +
                  (rhoTildeTwo σ (L.getD l.val ∅) e lam : ℂ) / 2) *
                ∏ i ∈ (L.getD l.val ∅).filter (fun i ↦ σ i = i),
                  xiFactorChi q (chiUnit h2u ϖ) (chiNegOne h2u ϖ) α e i lam := by
  rfl

/-- Explicit combinatorial right-hand side for $S_0(B, s)^{\mathbf{1}}$ in Theorem 4.2. -/
noncomputable def explicitSiegelZeroTriv (h2u : IsUnit (2 : 𝒪[F])) (ϖ : Fˣ) {n : ℕ}
    (α : Fin n → 𝒪[F]ˣ) (e : Fin n → ℤ) (s : ℂ) : ℂ :=
  let q : ℕ := Nat.card 𝓀[F]
  ∑ σ ∈ involutionSet n,
    (1 - (q : ℂ)⁻¹) ^ twoCycleCount σ *
    ∑ L ∈ sigmaPartitions n σ,
      (q : ℂ) ^ (-((twoCycleCount σ + partitionInversion L + sigmaCrossing σ L : ℕ) : ℤ)) *
      ∑ ν ∈ nuIndexSet σ L L.length e,
        ∏ l : Fin L.length,
          let lam : ℤ := ∑ m ∈ Finset.univ.filter (· ≤ l), ν m
          (q : ℂ) ^ ((1 / 2 : ℂ) * (ν l : ℂ) * (tailCount L l.val : ℂ) *
              (2 * s - 1 - (tailCount L l.val : ℂ)) +
            (rhoTildeTwo σ (L.getD l.val ∅) e lam : ℂ) / 2) *
          ∏ i ∈ (L.getD l.val ∅).filter (fun i ↦ σ i = i),
            xiFactorTriv q (chiUnit h2u ϖ) (chiNegOne h2u ϖ) α e i lam

/-- Explicit formula for `explicitSiegelZeroTriv`. -/
theorem explicitSiegelZeroTriv_def (h2u : IsUnit (2 : 𝒪[F])) (ϖ : Fˣ) {n : ℕ}
    (α : Fin n → 𝒪[F]ˣ) (e : Fin n → ℤ) (s : ℂ) :
    explicitSiegelZeroTriv h2u ϖ α e s =
      let q : ℕ := Nat.card 𝓀[F]
      ∑ σ ∈ involutionSet n,
        (1 - (q : ℂ)⁻¹) ^ twoCycleCount σ *
        ∑ L ∈ sigmaPartitions n σ,
          (q : ℂ) ^ (-((twoCycleCount σ + partitionInversion L + sigmaCrossing σ L : ℕ) : ℤ)) *
          ∑ ν ∈ nuIndexSet σ L L.length e,
            ∏ l : Fin L.length,
              let lam : ℤ := ∑ m ∈ Finset.univ.filter (· ≤ l), ν m
              (q : ℂ) ^ ((1 / 2 : ℂ) * (ν l : ℂ) * (tailCount L l.val : ℂ) *
                  (2 * s - 1 - (tailCount L l.val : ℂ)) +
                (rhoTildeTwo σ (L.getD l.val ∅) e lam : ℂ) / 2) *
              ∏ i ∈ (L.getD l.val ∅).filter (fun i ↦ σ i = i),
                xiFactorTriv q (chiUnit h2u ϖ) (chiNegOne h2u ϖ) α e i lam := by
  rfl

/-- Explicit combinatorial right-hand side for $S_t(B, s)^\chi$ ($0 \le t \le n$) in
Theorems 1.2 and 5.1. -/
noncomputable def explicitSiegelSeriesChi (h2u : IsUnit (2 : 𝒪[F]))
    {ψ : AddChar F ℂ} (hψ : IsSmoothUnitaryAddChar ψ) (ϖ : Fˣ) {n : ℕ}
    (t : ℕ) (α : Fin n → 𝒪[F]ˣ) (e : Fin n → ℤ) (s : ℂ) : ℂ :=
  let q : ℕ := Nat.card 𝓀[F]
  weilConstant hψ (two_ne_zero_of_isUnit_int h2u) ϖ ^ (n - t) *
    ∑ σ ∈ involutionSet n,
      (1 - (q : ℂ)⁻¹) ^ twoCycleCount σ * (q : ℂ) ^ (-(twoCycleCount σ : ℤ)) *
      ∑ L ∈ sigmaPartitions n σ,
        ∑ k ∈ (Finset.range (L.length + 1)).filter (fun k ↦ tailCount L k = t),
          (q : ℂ) ^ (-((partitionInversion L + sigmaCrossing σ L : ℕ) : ℤ)) *
          (((1 - (q : ℂ)⁻¹) ^ (∑ l ∈ Finset.Ico k L.length,
                blockFixedCount σ (L.getD l ∅)) *
              (q : ℂ) ^ tailTriangular L k) /
            ∏ l ∈ Finset.Ico k L.length, ((q : ℂ) ^ tailTriangular L l - 1)) *
          ∑ ν ∈ nuIndexSet σ L k e,
            ∏ l : Fin k,
              let lam : ℤ := ∑ m ∈ Finset.univ.filter (· ≤ l), ν m
              chiNegOne h2u ϖ ^ (ν l * ((tailCount L l.val : ℤ) - (tailCount L k : ℤ))) *
              (q : ℂ) ^ ((ν l : ℂ) *
                  ((s * (tailCount L l.val : ℂ) - (tailTriangular L l.val : ℂ)) -
                   (s * (tailCount L k : ℂ) - (tailTriangular L k : ℂ))) +
                (rhoTildeTwo σ (L.getD l.val ∅) e lam : ℂ) / 2) *
              ∏ i ∈ (L.getD l.val ∅).filter (fun i ↦ σ i = i),
                xiFactorChi q (chiUnit h2u ϖ) (chiNegOne h2u ϖ) α e i lam

/-- Explicit formula for `explicitSiegelSeriesChi`. -/
theorem explicitSiegelSeriesChi_def (h2u : IsUnit (2 : 𝒪[F]))
    {ψ : AddChar F ℂ} (hψ : IsSmoothUnitaryAddChar ψ) (ϖ : Fˣ) {n : ℕ}
    (t : ℕ) (α : Fin n → 𝒪[F]ˣ) (e : Fin n → ℤ) (s : ℂ) :
    explicitSiegelSeriesChi h2u hψ ϖ t α e s =
      let q : ℕ := Nat.card 𝓀[F]
      weilConstant hψ (two_ne_zero_of_isUnit_int h2u) ϖ ^ (n - t) *
        ∑ σ ∈ involutionSet n,
          (1 - (q : ℂ)⁻¹) ^ twoCycleCount σ * (q : ℂ) ^ (-(twoCycleCount σ : ℤ)) *
          ∑ L ∈ sigmaPartitions n σ,
            ∑ k ∈ (Finset.range (L.length + 1)).filter (fun k ↦ tailCount L k = t),
              (q : ℂ) ^ (-((partitionInversion L + sigmaCrossing σ L : ℕ) : ℤ)) *
              (((1 - (q : ℂ)⁻¹) ^ (∑ l ∈ Finset.Ico k L.length,
                    blockFixedCount σ (L.getD l ∅)) *
                  (q : ℂ) ^ tailTriangular L k) /
                ∏ l ∈ Finset.Ico k L.length, ((q : ℂ) ^ tailTriangular L l - 1)) *
              ∑ ν ∈ nuIndexSet σ L k e,
                ∏ l : Fin k,
                  let lam : ℤ := ∑ m ∈ Finset.univ.filter (· ≤ l), ν m
                  chiNegOne h2u ϖ ^ (ν l * ((tailCount L l.val : ℤ) - (tailCount L k : ℤ))) *
                  (q : ℂ) ^ ((ν l : ℂ) *
                      ((s * (tailCount L l.val : ℂ) - (tailTriangular L l.val : ℂ)) -
                       (s * (tailCount L k : ℂ) - (tailTriangular L k : ℂ))) +
                    (rhoTildeTwo σ (L.getD l.val ∅) e lam : ℂ) / 2) *
                  ∏ i ∈ (L.getD l.val ∅).filter (fun i ↦ σ i = i),
                    xiFactorChi q (chiUnit h2u ϖ) (chiNegOne h2u ϖ) α e i lam := by
  rfl

/-- Combinatorial sum in Proposition 5.1 (Section 5.1, $\varphi = f_n$). -/
noncomputable def prop51CombinatorialSum (q : ℕ) (n : ℕ) : ℂ :=
  ∑ σ ∈ involutionSet n,
    (1 - (q : ℂ)⁻¹) ^ (n - twoCycleCount σ) * (q : ℂ) ^ (-(twoCycleCount σ : ℤ)) *
    ∑ L ∈ sigmaPartitions n σ,
      (q : ℂ) ^ (-((partitionInversion L + sigmaCrossing σ L : ℕ) : ℤ)) *
      ((q : ℂ) ^ (n * (n + 1) / 2) /
        ∏ l ∈ Finset.range L.length, ((q : ℂ) ^ tailTriangular L l - 1))

/-- Explicit formula for `prop51CombinatorialSum`. -/
theorem prop51CombinatorialSum_def (q : ℕ) (n : ℕ) :
    prop51CombinatorialSum q n =
      ∑ σ ∈ involutionSet n,
        (1 - (q : ℂ)⁻¹) ^ (n - twoCycleCount σ) * (q : ℂ) ^ (-(twoCycleCount σ : ℤ)) *
        ∑ L ∈ sigmaPartitions n σ,
          (q : ℂ) ^ (-((partitionInversion L + sigmaCrossing σ L : ℕ) : ℤ)) *
          ((q : ℂ) ^ (n * (n + 1) / 2) /
            ∏ l ∈ Finset.range L.length, ((q : ℂ) ^ tailTriangular L l - 1)) := by
  rfl

private theorem list_drop_sum_lt {n : ℕ} {L : List (Finset (Fin n))}
    (hne : ∀ S ∈ L, S.Nonempty) {j k : ℕ} (hjk : j < k) (hk : k ≤ L.length) :
    ((L.drop k).map Finset.card).sum < ((L.drop j).map Finset.card).sum := by
  induction L generalizing j k with
  | nil => simp at hk; omega
  | cons a t ih =>
    rcases j with _ | j
    · rcases k with _ | k
      · omega
      · simp only [List.drop_zero, List.drop_succ_cons, List.map_cons, List.sum_cons]
        have ha : 0 < a.card := Finset.card_pos.mpr (hne a List.mem_cons_self)
        have hle : ((t.drop k).map Finset.card).sum ≤ (t.map Finset.card).sum := by
          have hsp := List.take_append_drop k t
          have hmap := congrArg (fun M ↦ (M.map Finset.card).sum) hsp
          simp only [List.map_append, List.sum_append] at hmap
          omega
        omega
    · rcases k with _ | k
      · omega
      · simp only [List.drop_succ_cons]
        exact ih (fun S hS ↦ hne S (List.mem_cons_of_mem _ hS))
          (Nat.lt_of_succ_lt_succ hjk) (Nat.le_of_succ_le_succ hk)

private theorem tailCount_strictAnti {n : ℕ} {σ : Equiv.Perm (Fin n)} {L : List (Finset (Fin n))}
    (hL : IsSigmaPartition σ L) {j k : ℕ} (hjk : j < k) (hk : k ≤ L.length) :
    tailCount L k < tailCount L j := by
  rw [tailCount_def, tailCount_def]
  exact list_drop_sum_lt ((isSigmaPartition_def σ L).mp hL).1 hjk hk

private theorem card_foldr_union_eq_sum {n : ℕ} {L : List (Finset (Fin n))}
    (h1 : L.Pairwise Disjoint) :
    (L.foldr (· ∪ ·) (∅ : Finset (Fin n))).card = (L.map Finset.card).sum := by
  induction L with
  | nil => simp
  | cons a t ih =>
    simp only [List.foldr_cons, List.map_cons, List.sum_cons]
    have hpw := List.pairwise_cons.mp h1
    have hdisj : Disjoint a (t.foldr (· ∪ ·) (∅ : Finset (Fin n))) := by
      rw [Finset.disjoint_right]
      intro x hx
      have : ∃ b ∈ t, x ∈ b := by
        clear hpw ih h1
        induction t with
        | nil => simp at hx
        | cons c cs ihc =>
          simp only [List.foldr_cons, Finset.mem_union] at hx
          rcases hx with hx | hx
          · exact ⟨c, List.mem_cons_self, hx⟩
          · obtain ⟨b, hb, hxb⟩ := ihc hx
            exact ⟨b, List.mem_cons_of_mem _ hb, hxb⟩
      obtain ⟨b, hb, hxb⟩ := this
      exact Finset.disjoint_right.mp (hpw.1 b hb) hxb
    rw [Finset.card_union_of_disjoint hdisj, ih hpw.2]

private theorem tailCount_zero_of_isSigmaPartition {n : ℕ} {σ : Equiv.Perm (Fin n)}
    {L : List (Finset (Fin n))} (hL : IsSigmaPartition σ L) :
    tailCount L 0 = n := by
  rcases (isSigmaPartition_def σ L).mp hL with ⟨_, h1, _, h2⟩
  rw [tailCount_def, List.drop_zero, ← card_foldr_union_eq_sum h1, h2, Finset.card_univ,
    Fintype.card_fin]

private theorem card_filter_foldr_union_eq_sum {n : ℕ} (σ : Equiv.Perm (Fin n))
    {L : List (Finset (Fin n))} (h1 : L.Pairwise Disjoint) :
    ((L.foldr (· ∪ ·) (∅ : Finset (Fin n))).filter (fun i ↦ σ i = i)).card =
      (L.map fun S ↦ blockFixedCount σ S).sum := by
  induction L with
  | nil => simp
  | cons a t ih =>
    simp only [List.foldr_cons, List.map_cons, List.sum_cons, Finset.filter_union]
    have hpw := List.pairwise_cons.mp h1
    have hdisj : Disjoint (a.filter fun i ↦ σ i = i)
        ((t.foldr (· ∪ ·) (∅ : Finset (Fin n))).filter fun i ↦ σ i = i) := by
      rw [Finset.disjoint_right]
      intro x hx
      simp only [Finset.mem_filter] at hx ⊢
      intro hxa
      have : ∃ b ∈ t, x ∈ b := by
        clear hpw ih h1 hxa
        induction t with
        | nil => simp at hx
        | cons c cs ihc =>
          simp only [List.foldr_cons, Finset.mem_union] at hx
          rcases hx.1 with hx1 | hx1
          · exact ⟨c, List.mem_cons_self, hx1⟩
          · obtain ⟨b, hb, hxb⟩ := ihc ⟨hx1, hx.2⟩
            exact ⟨b, List.mem_cons_of_mem _ hb, hxb⟩
      obtain ⟨b, hb, hxb⟩ := this
      exact Finset.disjoint_left.mp (hpw.1 b hb) hxa.1 hxb
    rw [Finset.card_union_of_disjoint hdisj, ih hpw.2, blockFixedCount_def]

private theorem sum_blockFixedCount_of_isSigmaPartition {n : ℕ} {σ : Equiv.Perm (Fin n)}
    {L : List (Finset (Fin n))} (hL : IsSigmaPartition σ L) :
    ∑ l ∈ Finset.Ico 0 L.length, blockFixedCount σ (L.getD l ∅) = fixedCount σ := by
  rcases (isSigmaPartition_def σ L).mp hL with ⟨_, h1, _, h2⟩
  rw [fixedCount_def, ← h2, card_filter_foldr_union_eq_sum σ h1,
    Nat.Ico_zero_eq_range, ← Fin.sum_univ_eq_sum_range]
  have hofFn : (L.map fun S ↦ blockFixedCount σ S).sum =
      ∑ i : Fin L.length, blockFixedCount σ L[i.val] := by
    rw [← List.sum_ofFn]; congr 1
    apply List.ext_getElem <;> simp
  rw [hofFn]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [List.getD_eq_getElem _ _ i.isLt]

private theorem tailTriangular_eq_cast (m : ℕ) :
    ((m * (m + 1) / 2 : ℕ) : ℂ) = (1 / 2 : ℂ) * (m : ℂ) * ((m : ℂ) + 1) := by
  have heven : 2 ∣ m * (m + 1) := (Nat.even_mul_succ_self m).two_dvd
  have hnat : ((m * (m + 1) / 2 : ℕ) : ℂ) * 2 = ((m * (m + 1) : ℕ) : ℂ) := by
    exact_mod_cast Nat.div_mul_cancel heven
  push_cast at hnat
  linear_combination hnat / 2

/-- Specialization of `explicitSiegelSeriesChi` at $t = 0$ equals `explicitSiegelZeroChi`. -/
theorem explicitSiegelSeriesChi_zero (h2u : IsUnit (2 : 𝒪[F]))
    {ψ : AddChar F ℂ} (hψ : IsSmoothUnitaryAddChar ψ) (ϖ : Fˣ) {n : ℕ}
    (α : Fin n → 𝒪[F]ˣ) (e : Fin n → ℤ) (s : ℂ) :
    explicitSiegelSeriesChi h2u hψ ϖ 0 α e s = explicitSiegelZeroChi h2u hψ ϖ α e s := by
  have hq0 : (Nat.card 𝓀[F] : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.card_pos (α := 𝓀[F])).ne'
  rw [explicitSiegelSeriesChi_def, explicitSiegelZeroChi_def, Nat.sub_zero]
  dsimp only
  congr 1
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  rw [mul_assoc, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun L hL ↦ ?_
  have hpart : IsSigmaPartition σ L := mem_sigmaPartitions_iff.mp hL
  have hfilt : (Finset.range (L.length + 1)).filter (fun k ↦ tailCount L k = 0) = {L.length} := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
    constructor
    · rintro ⟨hk, htc⟩
      by_contra hne
      have hlt : k < L.length := by omega
      have hgt := tailCount_strictAnti hpart hlt le_rfl
      rw [tailCount_of_length_le L le_rfl] at hgt
      omega
    · rintro rfl
      exact ⟨Nat.lt_succ_self _, tailCount_of_length_le L le_rfl⟩
  rw [hfilt, Finset.sum_singleton]
  have htc : tailCount L L.length = 0 := tailCount_of_length_le L le_rfl
  have htt : tailTriangular L L.length = 0 := tailTriangular_of_length_le L le_rfl
  simp only [Finset.Ico_self, Finset.sum_empty, Finset.prod_empty, pow_zero, htt, mul_one,
    div_one, htc, Nat.cast_zero, sub_zero, mul_zero]
  rw [← mul_assoc]
  congr 1
  · rw [← zpow_add₀ hq0]
    congr 1
    push_cast
    ring
  · refine Finset.sum_congr rfl fun ν _ ↦ ?_
    refine Finset.prod_congr rfl fun l _ ↦ ?_
    congr 2
    congr 1
    rw [tailTriangular_def, tailTriangular_eq_cast (tailCount L l.val)]
    ring

/-- Specialization of `explicitSiegelSeriesChi` at $t = n$ equals `prop51CombinatorialSum`. -/
theorem explicitSiegelSeriesChi_self (h2u : IsUnit (2 : 𝒪[F]))
    {ψ : AddChar F ℂ} (hψ : IsSmoothUnitaryAddChar ψ) (ϖ : Fˣ) {n : ℕ}
    (α : Fin n → 𝒪[F]ˣ) (e : Fin n → ℤ) (s : ℂ) :
    explicitSiegelSeriesChi h2u hψ ϖ n α e s =
      prop51CombinatorialSum (Nat.card 𝓀[F]) n := by
  rw [explicitSiegelSeriesChi_def, prop51CombinatorialSum_def, Nat.sub_self, pow_zero, one_mul]
  refine Finset.sum_congr rfl fun σ hσ ↦ ?_
  have hfix : fixedCount σ + 2 * twoCycleCount σ = n :=
    fixedCount_add_two_mul_twoCycleCount hσ
  have hsub : twoCycleCount σ + fixedCount σ = n - twoCycleCount σ := by omega
  rw [← hsub, pow_add]
  have hpull : ∀ L ∈ sigmaPartitions n σ,
      (∑ k ∈ (Finset.range (L.length + 1)).filter (fun k ↦ tailCount L k = n),
        (Nat.card 𝓀[F] : ℂ) ^ (-((partitionInversion L + sigmaCrossing σ L : ℕ) : ℤ)) *
        (((1 - (Nat.card 𝓀[F] : ℂ)⁻¹) ^ (∑ l ∈ Finset.Ico k L.length,
              blockFixedCount σ (L.getD l ∅)) *
            (Nat.card 𝓀[F] : ℂ) ^ tailTriangular L k) /
          ∏ l ∈ Finset.Ico k L.length, ((Nat.card 𝓀[F] : ℂ) ^ tailTriangular L l - 1)) *
        ∑ ν ∈ nuIndexSet σ L k e,
          ∏ l : Fin k,
            chiNegOne h2u ϖ ^ (ν l * ((tailCount L l.val : ℤ) - (tailCount L k : ℤ))) *
            (Nat.card 𝓀[F] : ℂ) ^ ((ν l : ℂ) *
                ((s * (tailCount L l.val : ℂ) - (tailTriangular L l.val : ℂ)) -
                 (s * (tailCount L k : ℂ) - (tailTriangular L k : ℂ))) +
              (rhoTildeTwo σ (L.getD l.val ∅) e
                (∑ m ∈ Finset.univ.filter (· ≤ l), ν m) : ℂ) / 2) *
            ∏ i ∈ (L.getD l.val ∅).filter (fun i ↦ σ i = i),
              xiFactorChi (Nat.card 𝓀[F]) (chiUnit h2u ϖ) (chiNegOne h2u ϖ) α e i
                (∑ m ∈ Finset.univ.filter (· ≤ l), ν m)) =
      (1 - (Nat.card 𝓀[F] : ℂ)⁻¹) ^ fixedCount σ *
        ((Nat.card 𝓀[F] : ℂ) ^ (-((partitionInversion L + sigmaCrossing σ L : ℕ) : ℤ)) *
          ((Nat.card 𝓀[F] : ℂ) ^ (n * (n + 1) / 2) /
            ∏ l ∈ Finset.range L.length, ((Nat.card 𝓀[F] : ℂ) ^ tailTriangular L l - 1))) := by
    intro L hL
    have hpart : IsSigmaPartition σ L := mem_sigmaPartitions_iff.mp hL
    have hfilt : (Finset.range (L.length + 1)).filter (fun k ↦ tailCount L k = n) = {0} := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
      constructor
      · rintro ⟨hk, htc⟩
        by_contra hne
        have hpos : 0 < k := Nat.pos_of_ne_zero hne
        have hlt := tailCount_strictAnti hpart hpos (Nat.lt_succ_iff.mp hk)
        rw [tailCount_zero_of_isSigmaPartition hpart] at hlt
        omega
      · rintro rfl
        exact ⟨Nat.succ_pos _, tailCount_zero_of_isSigmaPartition hpart⟩
    rw [hfilt, Finset.sum_singleton]
    have hnu0 : nuIndexSet σ L 0 e = {Fin.elim0} := by
      ext ν
      simp only [mem_nuIndexSet_iff, Finset.mem_singleton]
      constructor
      · intro _; ext i; exact Fin.elim0 i
      · intro _; exact ⟨fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i⟩
    rw [hnu0, Finset.sum_singleton, Fin.prod_univ_zero, mul_one,
      sum_blockFixedCount_of_isSigmaPartition hpart, tailTriangular_def,
      tailCount_zero_of_isSigmaPartition hpart, Nat.Ico_zero_eq_range]
    ring
  rw [Finset.sum_congr rfl hpull, ← Finset.mul_sum]
  ring

end Papers.arxiv_2302_04429
