module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rodrigo Raya, "Combinatory Array Logic with
   Sums", arXiv:2311.06582, https://arxiv.org/abs/2311.06582. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Nat.Size
public import Papers.arxiv_2311_06582.Papadimitriou
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Order.WellFounded
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Integer Carathéodory and Polyhedral Hilbert-Basis Bounds

This module re-exports `papadimitriou_small_solution` from `Papadimitriou.lean` and establishes
the remaining two integer-linear-algebra engines underlying the complexity analysis of `LIA^{card}`
and generalised powers with sums in Rodrigo Raya, *Combinatory Array Logic with Sums*
(`arXiv:2311.06582`):

1. **Eisenbrand–Shmonin integer Carathéodory theorem** (`integer_caratheodory`): every nonnegative
   integer conic combination of vectors in `{0, …, M}^d` uses at most
   `2 * d * (4 * d * (M + 1)).size` generators.
2. **Polyhedral semilinear decomposition** (`polyhedron_semilinear_decomp`, Pottier / Hilbert-basis
   bound): every integer polyhedron `{x : Fin n → ℕ | A *ᵥ x ≤ b}` is a finite union of linear sets
   `a + ∑ j, α j • b j` whose base vectors satisfy `A *ᵥ a ≤ b`, whose period vectors satisfy
   `A *ᵥ b ≤ 0`, and whose coordinates are bounded by `(n + r + 1) * (r * (B + 1)) ^ r`.

## Main results

* `Papers.arxiv_2311_06582.integer_caratheodory`
* `Papers.arxiv_2311_06582.polyhedron_semilinear_decomp`

## References

* F. Eisenbrand and G. Shmonin, *Carathéodory bounds for integer cones*, Oper. Res. Lett.
  34(5):564–568, 2006.
* L. Pottier, *Minimal solutions of linear diophantine systems: bounds and algorithms*, RTA 1991.
-/

namespace Papers.arxiv_2311_06582

public section

open Finset Matrix

/-! ### 1. Eisenbrand–Shmonin Integer Carathéodory Theorem -/

/-- Explicit polynomial cardinality bound for Eisenbrand–Shmonin integer Carathéodory
in dimension `d` with generator coordinate bound `M`. -/
@[expose] def caratheodoryBound (d M : ℕ) : ℕ :=
  2 * d * (4 * d * (M + 1)).size

theorem caratheodoryBound_eq (d M : ℕ) :
    caratheodoryBound d M = 2 * d * (4 * d * (M + 1)).size := rfl

private lemma two_pow_caratheodoryBound_gt (d M : ℕ) (hd : 1 ≤ d) :
    (caratheodoryBound d M * M + 1) ^ d < 2 ^ caratheodoryBound d M := by
  set q : ℕ := (4 * d * (M + 1)).size
  have h4pos : 4 * d * (M + 1) < 2 ^ q := Nat.lt_size_self _
  have hq_lt : q < 2 ^ q := Nat.lt_two_pow_self
  have hq_ge : 1 ≤ q := by
    by_contra h
    have hq0 : q = 0 := by omega
    rw [hq0, pow_zero] at h4pos
    have : 4 ≤ 4 * d * (M + 1) := by nlinarith
    omega
  have hbase : 2 * d * q * M + 1 < 2 ^ (2 * q) := by
    have hdq : 1 ≤ d * q := Nat.mul_pos hd hq_ge
    have h1 : 2 * d * q * M + 1 ≤ 4 * d * (M + 1) * q := by nlinarith
    have h2 : 4 * d * (M + 1) * q < 2 ^ q * 2 ^ q :=
      Nat.mul_lt_mul_of_lt_of_lt h4pos hq_lt
    have h3 : 2 ^ q * 2 ^ q = 2 ^ (2 * q) := by rw [← pow_add, two_mul]
    omega
  have hpow : (2 * d * q * M + 1) ^ d < (2 ^ (2 * q)) ^ d :=
    Nat.pow_lt_pow_left hbase (by omega)
  have hexp : (2 ^ (2 * q)) ^ d = 2 ^ (2 * d * q) := by
    rw [← pow_mul]
    congr 1
    ring
  simpa [caratheodoryBound, q, hexp] using hpow

/-- **Eisenbrand–Shmonin Integer Carathéodory Theorem**:
If `v : Fin d → ℕ` is a nonnegative integer combination `∑ i ∈ s, c i • g i` of generators
`g i : Fin d → ℕ` bounded componentwise by `M`, then there exists a subset `t ⊆ s` of size
`|t| ≤ caratheodoryBound d M = 2 * d * (4 * d * (M + 1)).size` and nonnegative integer
coefficients `c'` on `t` with the exact same sum `v = ∑ i ∈ t, c' i • g i`. -/
theorem integer_caratheodory {ι : Type*} {d M : ℕ}
    (s : Finset ι) (g : ι → Fin d → ℕ) (hg : ∀ i ∈ s, ∀ k, g i k ≤ M)
    (c : ι → ℕ) :
    ∃ (t : Finset ι) (c' : ι → ℕ),
      t ⊆ s ∧ t.card ≤ caratheodoryBound d M ∧
      (∀ k, ∑ i ∈ t, c' i * g i k = ∑ i ∈ s, c i * g i k) := by
  classical
  rcases eq_or_ne d 0 with rfl | hd0
  · exact ⟨∅, 0, Finset.empty_subset s, Nat.zero_le _, fun k => Fin.elim0 k⟩
  have hd : 1 ≤ d := Nat.pos_of_ne_zero hd0
  let v : Fin d → ℕ := fun k => ∑ i ∈ s, c i * g i k
  let Rep (t : Finset ι) : Prop :=
    t ⊆ s ∧ ∃ c' : ι → ℕ, ∀ k, ∑ i ∈ t, c' i * g i k = v k
  have hRep_s : ∃ n, ∃ t : Finset ι, t.card = n ∧ Rep t :=
    ⟨s.card, s, rfl, Subset.rfl, c, fun _ => rfl⟩
  obtain ⟨t, ht_card, ht_sub, c', hc'⟩ := Nat.find_spec hRep_s
  have ht_min : ∀ t' : Finset ι, Rep t' → t.card ≤ t'.card := fun t' ht' => by
    rw [ht_card]
    exact Nat.find_min' hRep_s ⟨t', rfl, ht'⟩
  refine ⟨t, c', ht_sub, ?_, hc'⟩
  by_contra hgt
  push Not at hgt
  set K : ℕ := caratheodoryBound d M
  obtain ⟨u, hu_sub, hu_card⟩ := Finset.exists_subset_card_eq (Nat.le_of_lt hgt)
  let f : Finset {i // i ∈ u} → (Fin d → Fin (K * M + 1)) := fun w k =>
    ⟨∑ i ∈ w, g i.1 k, by
      have h1 : ∑ i ∈ w, g i.1 k ≤ ∑ _i ∈ w, M :=
        Finset.sum_le_sum fun i _ => hg i.1 (ht_sub (hu_sub i.2)) k
      have h2 : ∑ _i ∈ w, M = w.card * M := by simp
      have h3 : w.card ≤ K := by
        calc w.card ≤ Fintype.card {i // i ∈ u} := Finset.card_le_univ w
          _ = u.card := Fintype.card_coe u
          _ = K := hu_card
      have h4 : w.card * M ≤ K * M := Nat.mul_le_mul_right M h3
      omega⟩
  have hcard_lt : Fintype.card (Fin d → Fin (K * M + 1)) < Fintype.card (Finset {i // i ∈ u}) := by
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, Fintype.card_finset,
      Fintype.card_coe, hu_card]
    exact two_pow_caratheodoryBound_gt d M hd
  obtain ⟨w1, w2, hne, hfeq⟩ := Fintype.exists_ne_map_eq_of_card_lt f hcard_lt
  let A : Finset ι := (w1 \ w2).map ⟨Subtype.val, Subtype.val_injective⟩
  let B : Finset ι := (w2 \ w1).map ⟨Subtype.val, Subtype.val_injective⟩
  have hA_sub : A ⊆ t := fun x hx => by
    obtain ⟨y, _, rfl⟩ := Finset.mem_map.mp hx; exact hu_sub y.2
  have hB_sub : B ⊆ t := fun x hx => by
    obtain ⟨y, _, rfl⟩ := Finset.mem_map.mp hx; exact hu_sub y.2
  have hdisj : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro x hxA hxB
    obtain ⟨y1, hy1, rfl⟩ := Finset.mem_map.mp hxA
    obtain ⟨y2, hy2, heq⟩ := Finset.mem_map.mp hxB
    have hy : y1 = y2 := Subtype.ext heq.symm
    subst hy
    exact (Finset.mem_sdiff.mp hy1).2 (Finset.mem_sdiff.mp hy2).1
  have hsum_AB : ∀ k, ∑ i ∈ A, g i k = ∑ i ∈ B, g i k := by
    intro k
    have hfeqk : ∑ i ∈ w1, g i.1 k = ∑ i ∈ w2, g i.1 k :=
      congrArg Fin.val (congrFun hfeq k)
    have hdj1 : Disjoint (w1 \ w2) (w1 ∩ w2) :=
      Finset.disjoint_left.mpr fun x hx1 hx2 =>
        (Finset.mem_sdiff.mp hx1).2 (Finset.mem_inter.mp hx2).2
    have hdj2 : Disjoint (w2 \ w1) (w2 ∩ w1) :=
      Finset.disjoint_left.mpr fun x hx1 hx2 =>
        (Finset.mem_sdiff.mp hx1).2 (Finset.mem_inter.mp hx2).2
    have hs1 : ∑ i ∈ w1, g i.1 k =
        ∑ i ∈ w1 \ w2, g i.1 k + ∑ i ∈ w1 ∩ w2, g i.1 k := by
      rw [← Finset.sum_union hdj1, Finset.sdiff_union_inter]
    have hs2 : ∑ i ∈ w2, g i.1 k =
        ∑ i ∈ w2 \ w1, g i.1 k + ∑ i ∈ w1 ∩ w2, g i.1 k := by
      rw [Finset.inter_comm, ← Finset.sum_union hdj2, Finset.sdiff_union_inter]
    have hdiff : ∑ i ∈ w1 \ w2, g i.1 k = ∑ i ∈ w2 \ w1, g i.1 k := by omega
    simpa [A, B, Finset.sum_map] using hdiff
  have hne_or : A.Nonempty ∨ B.Nonempty := by
    by_contra h
    push Not at h
    apply hne
    have h1 : w1 \ w2 = ∅ := by
      by_contra hne1
      obtain ⟨y, hy⟩ := Finset.nonempty_iff_ne_empty.mpr hne1
      have : y.1 ∈ A := Finset.mem_map.mpr ⟨y, hy, rfl⟩
      exact Finset.notMem_empty y.1 (h.1 ▸ this)
    have h2 : w2 \ w1 = ∅ := by
      by_contra hne2
      obtain ⟨y, hy⟩ := Finset.nonempty_iff_ne_empty.mpr hne2
      have : y.1 ∈ B := Finset.mem_map.mpr ⟨y, hy, rfl⟩
      exact Finset.notMem_empty y.1 (h.2 ▸ this)
    exact Finset.Subset.antisymm (Finset.sdiff_eq_empty_iff_subset.mp h1)
      (Finset.sdiff_eq_empty_iff_subset.mp h2)
  have hshrink : ∀ (P Q : Finset ι), P.Nonempty → P ⊆ t → Q ⊆ t → Disjoint P Q →
      (∀ k, ∑ i ∈ P, g i k = ∑ i ∈ Q, g i k) → False := by
    intro P Q hPne hPsub hQsub hPQ hsumPQ
    obtain ⟨i0, hi0P, hi0_min⟩ := Finset.exists_min_image P c' hPne
    set δ := c' i0
    let c'' : ι → ℕ := fun i =>
      if i ∈ P then c' i - δ else if i ∈ Q then c' i + δ else c' i
    have hc''_i0 : c'' i0 = 0 := by simp [c'', hi0P, δ]
    have hsum_c'' : ∀ k, ∑ i ∈ t, c'' i * g i k = v k := by
      intro k
      have hP_le : ∀ i ∈ P, δ ≤ c' i := fun i hi => hi0_min i hi
      have hZ : ((∑ i ∈ t, c'' i * g i k : ℕ) : ℤ) = ((∑ i ∈ t, c' i * g i k : ℕ) : ℤ) := by
        have hstep : ∀ i ∈ t,
            ((c'' i * g i k : ℕ) : ℤ) = ((c' i * g i k : ℕ) : ℤ) +
              (if i ∈ Q then (δ : ℤ) * g i k else 0) -
              (if i ∈ P then (δ : ℤ) * g i k else 0) := by
          intro i _
          by_cases hiP : i ∈ P
          · have hiQ : i ∉ Q := Finset.disjoint_left.mp hPQ hiP
            have hle := hP_le i hiP
            simp only [c'', hiP, hiQ, ↓reduceIte]
            zify [hle]
            ring
          · by_cases hiQ : i ∈ Q
            · simp only [c'', hiP, hiQ, ↓reduceIte]
              push_cast
              ring
            · simp only [c'', hiP, hiQ, ↓reduceIte]
              ring
        rw [Nat.cast_sum, Nat.cast_sum, Finset.sum_congr rfl hstep,
          Finset.sum_sub_distrib, Finset.sum_add_distrib]
        have hsumQ : ∑ i ∈ t, (if i ∈ Q then (δ : ℤ) * g i k else 0) =
            (δ : ℤ) * ∑ i ∈ Q, (g i k : ℤ) := by
          rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hQsub,
            Finset.mul_sum]
        have hsumP : ∑ i ∈ t, (if i ∈ P then (δ : ℤ) * g i k else 0) =
            (δ : ℤ) * ∑ i ∈ P, (g i k : ℤ) := by
          rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hPsub,
            Finset.mul_sum]
        rw [hsumQ, hsumP]
        have heqZ : ∑ i ∈ P, (g i k : ℤ) = ∑ i ∈ Q, (g i k : ℤ) := by
          exact_mod_cast hsumPQ k
        rw [heqZ]
        ring
      have hN : ∑ i ∈ t, c'' i * g i k = ∑ i ∈ t, c' i * g i k := by exact_mod_cast hZ
      exact hN.trans (hc' k)
    have hrep_erase : Rep (t.erase i0) := by
      refine ⟨(Finset.erase_subset i0 t).trans ht_sub, c'', fun k => ?_⟩
      have hsum := Finset.add_sum_erase t (fun j => c'' j * g j k) (hPsub hi0P)
      rw [hc''_i0, zero_mul, zero_add] at hsum
      exact hsum.trans (hsum_c'' k)
    have hle := ht_min (t.erase i0) hrep_erase
    have hlt := Finset.card_erase_lt_of_mem (hPsub hi0P)
    omega
  rcases hne_or with hAne | hBne
  · exact hshrink A B hAne hA_sub hB_sub hdisj hsum_AB
  · exact hshrink B A hBne hB_sub hA_sub hdisj.symm (fun k => (hsum_AB k).symm)

/-! ### 2. Polyhedral Semilinear Decomposition (Pottier / Hilbert-Basis Bound) -/

/-- Coordinate bound for the Hilbert basis of an `r × n` integer polyhedron `A x ≤ b` with
entries in `[-B, B]`. -/
@[expose] def hilbertBasisCoordBound (r n B : ℕ) : ℕ :=
  (n + r + 1) * (r * (B + 1)) ^ r

theorem hilbertBasisCoordBound_eq (r n B : ℕ) :
    hilbertBasisCoordBound r n B = (n + r + 1) * (r * (B + 1)) ^ r := rfl

/-- **Pottier / Hilbert-basis coordinate bound**: every `≤`-minimal nonzero nonnegative integer
solution to `M *ᵥ z = 0` (for `M : Matrix (Fin r) (Fin N) ℤ` with `|M i j| ≤ B`) satisfies
`z j ≤ N * (r * B) ^ r`. -/
private lemma minimal_nonneg_ker_bound {r N B : ℕ}
    {M : Matrix (Fin r) (Fin N) ℤ} (hB : 1 ≤ B) (hM : ∀ i j, |M i j| ≤ (B : ℤ))
    {z : Fin N → ℕ} (hz0 : z ≠ 0) (hMz : M *ᵥ (fun j => (z j : ℤ)) = 0)
    (hmin : ∀ w : Fin N → ℕ, w ≠ 0 → (∀ j, w j ≤ z j) →
      M *ᵥ (fun j => (w j : ℤ)) = 0 → w = z) :
    ∀ j, z j ≤ N * (r * B) ^ r := by
  classical
  rcases eq_or_ne r 0 with rfl | hr0
  · obtain ⟨j0, hj0⟩ := Function.ne_iff.mp hz0
    simp only [Pi.zero_apply] at hj0
    let e : Fin N → ℕ := Pi.single j0 1
    have he0 : e ≠ 0 := by
      intro h; have := congrFun h j0; simp [e] at this
    have hele : ∀ j, e j ≤ z j := fun j => by
      by_cases hj : j = j0
      · subst hj; simp only [e, Pi.single_eq_same]; omega
      · simp [e, hj]
    have hMe : M *ᵥ (fun j => (e j : ℤ)) = 0 := by ext i; exact Fin.elim0 i
    have hz_eq := hmin e he0 hele hMe
    intro j
    rw [← hz_eq]
    have hN1 : 1 ≤ N := Nat.pos_of_ne_zero (fun h => by subst h; exact Fin.elim0 j)
    by_cases hj : j = j0
    · subst hj; simpa [e] using hN1
    · simp [e, hj]
  let d : Fin N → ℚ := fun j => (z j : ℚ)
  have hMd : M.map (Int.cast : ℤ → ℚ) *ᵥ d = 0 := by
    ext i
    have hi := congrFun hMz i
    simp only [Matrix.mulVec, dotProduct, Pi.zero_apply] at hi ⊢
    have hQ : (∑ j : Fin N, ((M i j * (z j : ℤ)) : ℚ)) = 0 := by exact_mod_cast hi
    simpa [d] using hQ
  obtain ⟨L0, hL0, hL0_sum⟩ := conformal_kernel_decomp hB hM hMd
  let V := LinearMap.ker (M.map (Int.cast : ℤ → ℚ)).mulVecLin
  have hL0_mem : ∀ q ∈ L0, (fun j => (q.2 j : ℚ)) ∈ V := by
    intro q hq
    change M.map (Int.cast : ℤ → ℚ) *ᵥ (fun j => (q.2 j : ℚ)) = 0
    ext i
    have hi := congrFun (hL0 q hq).2.2.1 i
    simp only [Matrix.mulVec, dotProduct, Pi.zero_apply] at hi ⊢
    have hQ : (∑ j : Fin N, ((M i j * q.2 j) : ℚ)) = 0 := by exact_mod_cast hi
    simpa using hQ
  obtain ⟨L, hL_len, hL_prop, hL_sum⟩ :=
    caratheodory_subspace (V := V) L0 (fun q hq => (hL0 q hq).1) hL0_mem
  have hV_dim : Module.finrank ℚ V ≤ N := by
    have := Submodule.finrank_le V
    rwa [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at this
  have hq_nonneg : ∀ q ∈ L, ∀ j, 0 ≤ q.2 j := fun q hq j => by
    obtain ⟨_, q0, hq0_mem, hq_eq⟩ := hL_prop q hq
    have hs := (hL0 q0 hq0_mem).2.2.2.1 j
    rw [← hq_eq] at hs
    rcases eq_or_ne (z j) 0 with hzj | hzj
    · have : q.2 j = 0 := hs.2.2 (by simp [d, hzj])
      omega
    · exact hs.1 (by simp only [d]; exact_mod_cast Nat.pos_of_ne_zero hzj)
  by_cases hbig : ∃ q ∈ L, 1 ≤ q.1
  · obtain ⟨q, hq, hq1⟩ := hbig
    obtain ⟨hq_pos, q0, hq0_mem, hq_eq⟩ := hL_prop q hq
    obtain ⟨_, hq0_ne, hq0_ker, _, hq0_bd⟩ := hL0 q0 hq0_mem
    rw [← hq_eq] at hq0_ne hq0_ker hq0_bd
    let w : Fin N → ℕ := fun j => (q.2 j).toNat
    have hw_cast : ∀ j, (w j : ℤ) = q.2 j := fun j => Int.toNat_of_nonneg (hq_nonneg q hq j)
    have hw_ne : w ≠ 0 := by
      intro hw0
      apply hq0_ne
      ext j
      have := congrFun hw0 j
      simpa [← hw_cast j] using this
    have hw_le : ∀ j, w j ≤ z j := by
      intro j
      have hdj : (z j : ℚ) = (L.map fun p => p.1 * (p.2 j : ℚ)).sum :=
        (hL0_sum j).trans (hL_sum j).symm
      have hterm_nn : ∀ p ∈ L, 0 ≤ p.1 * (p.2 j : ℚ) := fun p hp =>
        mul_nonneg (hL_prop p hp).1.le (by exact_mod_cast hq_nonneg p hp j)
      have hle_sum : q.1 * (q.2 j : ℚ) ≤ (L.map fun p => p.1 * (p.2 j : ℚ)).sum :=
        List.single_le_sum (fun v hv => by
          obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hv; exact hterm_nn p hp)
          _ (List.mem_map_of_mem hq)
      have hQ : (w j : ℚ) ≤ (z j : ℚ) := by
        rw [hdj]
        have h1 : (w j : ℚ) = (q.2 j : ℚ) := by exact_mod_cast hw_cast j
        rw [h1]
        calc (q.2 j : ℚ) = 1 * (q.2 j : ℚ) := (one_mul _).symm
          _ ≤ q.1 * (q.2 j : ℚ) :=
            mul_le_mul_of_nonneg_right hq1 (by exact_mod_cast hq_nonneg q hq j)
          _ ≤ _ := hle_sum
      exact_mod_cast hQ
    have hMw : M *ᵥ (fun j => (w j : ℤ)) = 0 := by
      have : (fun j => (w j : ℤ)) = q.2 := funext hw_cast
      rw [this]; exact hq0_ker
    have hwz := hmin w hw_ne hw_le hMw
    intro j
    rw [← hwz]
    have hbd := hq0_bd j
    rw [← hw_cast j, abs_of_nonneg (Nat.cast_nonneg _)] at hbd
    have h1 : w j ≤ (r * B) ^ r := by exact_mod_cast hbd
    have hN1 : 1 ≤ N := Nat.pos_of_ne_zero (fun h => by subst h; exact Fin.elim0 j)
    exact h1.trans (Nat.le_mul_of_pos_left _ hN1)
  · push Not at hbig
    intro j
    set D : ℕ := (r * B) ^ r
    have hdj : (z j : ℚ) = (L.map fun p => p.1 * (p.2 j : ℚ)).sum :=
      (hL0_sum j).trans (hL_sum j).symm
    have hterm : ∀ q ∈ L, q.1 * (q.2 j : ℚ) ≤ (D : ℚ) := fun q hq => by
      obtain ⟨hq_pos, q0, hq0_mem, hq_eq⟩ := hL_prop q hq
      have hbd := (hL0 q0 hq0_mem).2.2.2.2 j
      rw [← hq_eq] at hbd
      have hq2 : (q.2 j : ℚ) ≤ (D : ℚ) := by
        have := (abs_le.mp hbd).2; exact_mod_cast this
      calc q.1 * (q.2 j : ℚ) ≤ q.1 * (D : ℚ) := mul_le_mul_of_nonneg_left hq2 hq_pos.le
        _ ≤ 1 * (D : ℚ) := mul_le_mul_of_nonneg_right (hbig q hq).le (Nat.cast_nonneg D)
        _ = (D : ℚ) := one_mul _
    have hgen : ∀ l : List (ℚ × (Fin N → ℤ)),
        (∀ q ∈ l, q.1 * (q.2 j : ℚ) ≤ (D : ℚ)) →
        (l.map fun q => q.1 * (q.2 j : ℚ)).sum ≤ (l.length : ℚ) * (D : ℚ) := by
      intro l hl
      induction l with
      | nil => simp
      | cons a tl ih =>
        simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
        linarith [hl a (by simp), ih fun q hq => hl q (by simp [hq])]
    have hQ : (z j : ℚ) ≤ (N : ℚ) * (D : ℚ) := by
      rw [hdj]
      have h1 := hgen L hterm
      have h2 : (L.length : ℚ) ≤ (N : ℚ) := by exact_mod_cast hL_len.trans hV_dim
      nlinarith [Nat.cast_nonneg (α := ℚ) D]
    exact_mod_cast hQ

/-- **Polyhedral semilinear decomposition (Pottier / Hilbert-basis theorem)**:
For any integer inequality system `A *ᵥ x ≤ b` (`A : Matrix (Fin r) (Fin n) ℤ`, `b : Fin r → ℤ`,
all entries bounded in absolute value by `B`), there exist finite sets of base vectors `bases`
and period vectors `periods` in `Fin n → ℕ` such that:
1. Every `a ∈ bases` satisfies `A *ᵥ a ≤ b` and `∀ j, a j ≤ hilbertBasisCoordBound r n B`.
2. Every `p ∈ periods` satisfies `A *ᵥ p ≤ 0` and `∀ j, p j ≤ hilbertBasisCoordBound r n B`.
3. For every `x : Fin n → ℕ`, `A *ᵥ x ≤ b` iff there exist `a ∈ bases` and `α : periods → ℕ`
   such that `x = a + ∑ p ∈ periods, α p • p`. -/
theorem polyhedron_semilinear_decomp {r n B : ℕ}
    (A : Matrix (Fin r) (Fin n) ℤ) (b : Fin r → ℤ)
    (hA : ∀ i j, |A i j| ≤ (B : ℤ)) (hb : ∀ i, |b i| ≤ (B : ℤ)) :
    ∃ (bases periods : Finset (Fin n → ℕ)),
      (∀ a ∈ bases, A *ᵥ (fun j => (a j : ℤ)) ≤ b ∧
        ∀ j, a j ≤ hilbertBasisCoordBound r n B) ∧
      (∀ p ∈ periods, A *ᵥ (fun j => (p j : ℤ)) ≤ 0 ∧
        ∀ j, p j ≤ hilbertBasisCoordBound r n B) ∧
      ∀ x : Fin n → ℕ, A *ᵥ (fun j => (x j : ℤ)) ≤ b ↔
        ∃ a ∈ bases, ∃ α : (Fin n → ℕ) → ℕ,
          ∀ j, x j = a j + ∑ p ∈ periods, α p * p j := by
  classical
  let N := n + r + 1
  let M : Matrix (Fin r) (Fin N) ℤ := fun i k =>
    if h1 : k.1 < n then A i ⟨k.1, h1⟩
    else if h2 : k.1 < n + r then (if k.1 - n = i.1 then 1 else 0)
    else -b i
  have hM_bd : ∀ i k, |M i k| ≤ ((B + 1 : ℕ) : ℤ) := by
    intro i k
    simp only [M]
    split_ifs with h1 h2 h3
    · exact (hA i ⟨k.1, h1⟩).trans (by omega)
    · norm_num
    · norm_num; positivity
    · rw [abs_neg]; exact (hb i).trans (by omega)
  let projX (z : Fin N → ℕ) : Fin n → ℕ := fun j => z ⟨j.1, by omega⟩
  let projS (z : Fin N → ℕ) : Fin r → ℕ := fun i => z ⟨n + i.1, by omega⟩
  let projT (z : Fin N → ℕ) : ℕ := z ⟨n + r, by omega⟩
  have hM_mulVec : ∀ (z : Fin N → ℕ) (i : Fin r),
      (M *ᵥ (fun k => (z k : ℤ))) i =
        (A *ᵥ (fun j => (projX z j : ℤ))) i + (projS z i : ℤ) - (projT z : ℤ) * b i := by
    intro z i
    change ∑ k : Fin N, M i k * (z k : ℤ) =
      (∑ j : Fin n, A i j * (z ⟨j.1, by omega⟩ : ℤ)) + (z ⟨n + i.1, by omega⟩ : ℤ) -
        (z ⟨n + r, by omega⟩ : ℤ) * b i
    let fM : ℕ → ℤ := fun k => if hk : k < N then M i ⟨k, hk⟩ * (z ⟨k, hk⟩ : ℤ) else 0
    have hlhs : ∑ k : Fin N, M i k * (z k : ℤ) = ∑ k ∈ Finset.range N, fM k := by
      rw [← Fin.sum_univ_eq_sum_range]
      exact Finset.sum_congr rfl fun k _ => by simp [fM, k.2]
    rw [hlhs]
    have hsplit : ∑ k ∈ Finset.range N, fM k =
        (∑ k ∈ Finset.range n, fM k) + (∑ k ∈ Finset.range r, fM (n + k)) + fM (n + r) := by
      change ∑ k ∈ Finset.range (n + r + 1), fM k = _
      rw [Finset.sum_range_succ, Finset.sum_range_add]
    rw [hsplit]
    have h1 : ∑ k ∈ Finset.range n, fM k = ∑ j : Fin n, A i j * (z ⟨j.1, by omega⟩ : ℤ) := by
      let fA : ℕ → ℤ := fun k => if hk : k < n then A i ⟨k, hk⟩ * (z ⟨k, by omega⟩ : ℤ) else 0
      have hrhs : ∑ j : Fin n, A i j * (z ⟨j.1, by omega⟩ : ℤ) = ∑ k ∈ Finset.range n, fA k := by
        rw [← Fin.sum_univ_eq_sum_range]
        exact Finset.sum_congr rfl fun j _ => by simp [fA, j.2]
      rw [hrhs]
      refine Finset.sum_congr rfl fun k hk => ?_
      have hkn : k < n := Finset.mem_range.mp hk
      have hkN : k < N := by omega
      simp [fM, fA, M, hkn, hkN]
    have h2 : ∑ k ∈ Finset.range r, fM (n + k) = (z ⟨n + i.1, by omega⟩ : ℤ) := by
      rw [Finset.sum_eq_single i.1]
      · have hiN : n + i.1 < N := by omega
        have hnot : ¬ n + i.1 < n := by omega
        have hlt : n + i.1 < n + r := by omega
        have hsub : n + i.1 - n = i.1 := by omega
        simp [fM, M, hiN, hnot, hlt, hsub]
      · intro k hk hne
        have hkr : k < r := Finset.mem_range.mp hk
        have hkN : n + k < N := by omega
        have hnot : ¬ n + k < n := by omega
        have hlt : n + k < n + r := by omega
        simp [fM, M, hkN, hnot, hlt, hne]
      · intro hni; exact absurd (Finset.mem_range.mpr i.2) hni
    have h3 : fM (n + r) = -(z ⟨n + r, by omega⟩ : ℤ) * b i := by
      have hN' : n + r < N := by omega
      have hnot1 : ¬ n + r < n := by omega
      simp [fM, M, hN', hnot1]; ring
    rw [h1, h2, h3]; ring
  set K : ℕ := hilbertBasisCoordBound r n B
  let box : Finset (Fin N → ℕ) := Fintype.piFinset fun _ => Finset.range (K + 1)
  have hmem_box : ∀ z : Fin N → ℕ, z ∈ box ↔ ∀ k, z k ≤ K := by
    intro z; simp [box]
  let isMinKer (z : Fin N → ℕ) : Prop :=
    z ≠ 0 ∧ M *ᵥ (fun k => (z k : ℤ)) = 0 ∧
      ∀ w : Fin N → ℕ, w ≠ 0 → (∀ k, w k ≤ z k) → M *ᵥ (fun k => (w k : ℤ)) = 0 → w = z
  let H0 : Finset (Fin N → ℕ) := box.filter fun z => isMinKer z ∧ projT z = 0
  let H1 : Finset (Fin N → ℕ) := box.filter fun z => isMinKer z ∧ projT z = 1
  have hH0_mem : ∀ z, z ∈ H0 ↔ isMinKer z ∧ projT z = 0 := by
    intro z
    simp only [H0, Finset.mem_filter, hmem_box]
    constructor
    · exact fun h => h.2
    · rintro ⟨hmin, ht0⟩
      refine ⟨?_, hmin, ht0⟩
      exact minimal_nonneg_ker_bound (Nat.succ_pos B) hM_bd hmin.1 hmin.2.1 hmin.2.2
  have hH1_mem : ∀ z, z ∈ H1 ↔ isMinKer z ∧ projT z = 1 := by
    intro z
    simp only [H1, Finset.mem_filter, hmem_box]
    constructor
    · exact fun h => h.2
    · rintro ⟨hmin, ht1⟩
      refine ⟨?_, hmin, ht1⟩
      exact minimal_nonneg_ker_bound (Nat.succ_pos B) hM_bd hmin.1 hmin.2.1 hmin.2.2
  have hgen0 : ∀ s : ℕ, ∀ z : Fin N → ℕ, ∑ k, z k = s →
      M *ᵥ (fun k => (z k : ℤ)) = 0 → projT z = 0 →
      ∃ β : (Fin N → ℕ) → ℕ, ∀ k, z k = ∑ h ∈ H0, β h * h k := by
    intro s
    induction s using Nat.strong_induction_on with
    | ind s ih =>
      intro z hsz hMz htz
      by_cases hz0 : z = 0
      · subst hz0; exact ⟨0, by simp⟩
      by_cases hmin : isMinKer z
      · have hzH0 : z ∈ H0 := (hH0_mem z).mpr ⟨hmin, htz⟩
        refine ⟨fun h => if h = z then 1 else 0, fun k => ?_⟩
        rw [Finset.sum_eq_single z]
        · simp
        · intro h _ hne; simp [hne]
        · intro hnot; exact absurd hzH0 hnot
      · have hnotmin : ¬ ∀ w : Fin N → ℕ, w ≠ 0 → (∀ k, w k ≤ z k) →
            M *ᵥ (fun k => (w k : ℤ)) = 0 → w = z := fun h => hmin ⟨hz0, hMz, h⟩
        push Not at hnotmin
        obtain ⟨w, hw0, hwle, hMw, hwne⟩ := hnotmin
        let z' : Fin N → ℕ := fun k => z k - w k
        have hw_sum_pos : 0 < ∑ k, w k := by
          obtain ⟨k0, hk0⟩ := Function.ne_iff.mp hw0
          exact Finset.sum_pos' (fun _ _ => Nat.zero_le _)
            ⟨k0, Finset.mem_univ k0, Nat.pos_of_ne_zero hk0⟩
        have hz'_sum_pos : 0 < ∑ k, z' k := by
          have hex : ∃ k, w k < z k := by
            by_contra hall; push Not at hall
            exact hwne (funext fun k => le_antisymm (hwle k) (hall k))
          obtain ⟨k0, hk0⟩ := hex
          exact Finset.sum_pos' (fun _ _ => Nat.zero_le _)
            ⟨k0, Finset.mem_univ k0, by simp [z']; omega⟩
        have hsum_add : (∑ k, w k) + (∑ k, z' k) = s := by
          rw [← hsz, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun k _ => by have := hwle k; simp [z']; omega
        have hMz' : M *ᵥ (fun k => (z' k : ℤ)) = 0 := by
          have hfun : (fun k => (z' k : ℤ)) = (fun k => (z k : ℤ)) - (fun k => (w k : ℤ)) := by
            ext k; have := hwle k; simp only [z', Pi.sub_apply]; omega
          rw [hfun, Matrix.mulVec_sub, hMz, hMw, sub_zero]
        have htw : projT w = 0 := by
          have := hwle ⟨n + r, by omega⟩; simp only [projT] at htz ⊢; omega
        have htz' : projT z' = 0 := by
          simp only [projT, z'] at htz ⊢; omega
        obtain ⟨β1, hβ1⟩ := ih (∑ k, w k) (by omega) w rfl hMw htw
        obtain ⟨β2, hβ2⟩ := ih (∑ k, z' k) (by omega) z' rfl hMz' htz'
        refine ⟨fun h => β1 h + β2 h, fun k => ?_⟩
        have hzk : z k = w k + z' k := by have := hwle k; simp [z']; omega
        rw [hzk, hβ1 k, hβ2 k, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun h _ => by ring
  have hgen1 : ∀ s : ℕ, ∀ z : Fin N → ℕ, ∑ k, z k = s →
      M *ᵥ (fun k => (z k : ℤ)) = 0 → projT z = 1 →
      ∃ h1 ∈ H1, ∃ β : (Fin N → ℕ) → ℕ, ∀ k, z k = h1 k + ∑ h ∈ H0, β h * h k := by
    intro s
    induction s using Nat.strong_induction_on with
    | ind s ih =>
      intro z hsz hMz htz
      have hz0 : z ≠ 0 := fun h => by
        have := congrFun h ⟨n + r, by omega⟩
        simp only [Pi.zero_apply] at this
        simp [projT] at htz
        omega
      by_cases hmin : isMinKer z
      · exact ⟨z, (hH1_mem z).mpr ⟨hmin, htz⟩, 0, by simp⟩
      · have hnotmin : ¬ ∀ w : Fin N → ℕ, w ≠ 0 → (∀ k, w k ≤ z k) →
            M *ᵥ (fun k => (w k : ℤ)) = 0 → w = z := fun h => hmin ⟨hz0, hMz, h⟩
        push Not at hnotmin
        obtain ⟨w, hw0, hwle, hMw, hwne⟩ := hnotmin
        let z' : Fin N → ℕ := fun k => z k - w k
        have hw_sum_pos : 0 < ∑ k, w k := by
          obtain ⟨k0, hk0⟩ := Function.ne_iff.mp hw0
          exact Finset.sum_pos' (fun _ _ => Nat.zero_le _)
            ⟨k0, Finset.mem_univ k0, Nat.pos_of_ne_zero hk0⟩
        have hz'_sum_pos : 0 < ∑ k, z' k := by
          have hex : ∃ k, w k < z k := by
            by_contra hall; push Not at hall
            exact hwne (funext fun k => le_antisymm (hwle k) (hall k))
          obtain ⟨k0, hk0⟩ := hex
          exact Finset.sum_pos' (fun _ _ => Nat.zero_le _)
            ⟨k0, Finset.mem_univ k0, by simp [z']; omega⟩
        have hsum_add : (∑ k, w k) + (∑ k, z' k) = s := by
          rw [← hsz, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun k _ => by have := hwle k; simp [z']; omega
        have hMz' : M *ᵥ (fun k => (z' k : ℤ)) = 0 := by
          have hfun : (fun k => (z' k : ℤ)) = (fun k => (z k : ℤ)) - (fun k => (w k : ℤ)) := by
            ext k; have := hwle k; simp only [z', Pi.sub_apply]; omega
          rw [hfun, Matrix.mulVec_sub, hMz, hMw, sub_zero]
        have htw_le : projT w ≤ 1 := by
          have := hwle ⟨n + r, by omega⟩; simp only [projT] at htz ⊢; omega
        rcases Nat.le_one_iff_eq_zero_or_eq_one.mp htw_le with htw0 | htw1
        · have htz'1 : projT z' = 1 := by simp only [projT, z'] at htz htw0 ⊢; omega
          obtain ⟨βw, hβw⟩ := hgen0 (∑ k, w k) w rfl hMw htw0
          obtain ⟨h1, hh1, βz', hβz'⟩ := ih (∑ k, z' k) (by omega) z' rfl hMz' htz'1
          refine ⟨h1, hh1, fun h => βw h + βz' h, fun k => ?_⟩
          have hzk : z k = w k + z' k := by have := hwle k; simp [z']; omega
          rw [hzk, hβw k, hβz' k]
          have hsplitSum : ∑ h ∈ H0, (βw h + βz' h) * h k =
              (∑ h ∈ H0, βw h * h k) + (∑ h ∈ H0, βz' h * h k) := by
            rw [← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun h _ => by ring
          rw [hsplitSum]; ring
        · have htz'0 : projT z' = 0 := by simp only [projT, z'] at htz htw1 ⊢; omega
          obtain ⟨h1, hh1, βw, hβw⟩ := ih (∑ k, w k) (by omega) w rfl hMw htw1
          obtain ⟨βz', hβz'⟩ := hgen0 (∑ k, z' k) z' rfl hMz' htz'0
          refine ⟨h1, hh1, fun h => βw h + βz' h, fun k => ?_⟩
          have hzk : z k = w k + z' k := by have := hwle k; simp [z']; omega
          rw [hzk, hβw k, hβz' k]
          have hsplitSum : ∑ h ∈ H0, (βw h + βz' h) * h k =
              (∑ h ∈ H0, βw h * h k) + (∑ h ∈ H0, βz' h * h k) := by
            rw [← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun h _ => by ring
          rw [hsplitSum]; ring
  let bases : Finset (Fin n → ℕ) := H1.image projX
  let periods : Finset (Fin n → ℕ) := H0.image projX
  refine ⟨bases, periods, ?_, ?_, ?_⟩
  · intro a ha
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨hz_min, htz⟩ := (hH1_mem z).mp hz
    have hbox := (Finset.mem_filter.mp hz).1
    refine ⟨fun i => ?_, fun j => (hmem_box z).mp hbox ⟨j.1, by omega⟩⟩
    have hi := hM_mulVec z i
    rw [hz_min.2.1, Pi.zero_apply, htz] at hi
    simp only [Nat.cast_one, one_mul] at hi
    have hs : (0 : ℤ) ≤ (projS z i : ℤ) := Nat.cast_nonneg _
    linarith
  · intro p hp
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨hz_min, htz⟩ := (hH0_mem z).mp hz
    have hbox := (Finset.mem_filter.mp hz).1
    refine ⟨fun i => ?_, fun j => (hmem_box z).mp hbox ⟨j.1, by omega⟩⟩
    have hi := hM_mulVec z i
    rw [hz_min.2.1, Pi.zero_apply, htz] at hi
    simp only [Nat.cast_zero, zero_mul, sub_zero] at hi
    have hs : (0 : ℤ) ≤ (projS z i : ℤ) := Nat.cast_nonneg _
    change (A *ᵥ fun j => (projX z j : ℤ)) i ≤ 0
    linarith
  · intro x
    constructor
    · intro hAx
      let z : Fin N → ℕ := fun k =>
        if h1 : k.1 < n then x ⟨k.1, h1⟩
        else if h2 : k.1 < n + r then
          (b ⟨k.1 - n, by omega⟩ - (A *ᵥ fun j => (x j : ℤ)) ⟨k.1 - n, by omega⟩).toNat
        else 1
      have hpx : projX z = x := by
        ext j; simp [projX, z, j.2]
      have hps : ∀ i : Fin r, (projS z i : ℤ) = b i - (A *ᵥ fun j => (x j : ℤ)) i := by
        intro i
        have h1 : ¬ n + i.1 < n := by omega
        have h2 : n + i.1 < n + r := by omega
        have hsub : (⟨n + i.1 - n, by omega⟩ : Fin r) = i := Fin.ext (by dsimp; omega)
        simp only [projS, z, h1, h2, ↓reduceDIte, hsub]
        exact Int.toNat_of_nonneg (sub_nonneg.mpr (hAx i))
      have hpt : projT z = 1 := by
        have h1 : ¬ n + r < n := by omega
        simp [projT, z, h1]
      have hMz : M *ᵥ (fun k => (z k : ℤ)) = 0 := by
        ext i
        rw [hM_mulVec z i, hpx, hps i, hpt]
        simp only [Nat.cast_one, one_mul, Pi.zero_apply]
        ring
      obtain ⟨h1, hh1, β, hβ⟩ := hgen1 (∑ k, z k) z rfl hMz hpt
      refine ⟨projX h1, Finset.mem_image_of_mem projX hh1,
        fun p => ∑ h ∈ H0.filter (fun h => projX h = p), β h, fun j => ?_⟩
      have hj := hβ ⟨j.1, by omega⟩
      have hxj : z ⟨j.1, by omega⟩ = x j := congrFun hpx j
      rw [hxj] at hj
      rw [hj]
      congr 1
      have hfiber : ∑ h ∈ H0, β h * h ⟨j.1, by omega⟩ =
          ∑ p ∈ periods, ∑ h ∈ H0.filter (fun h => projX h = p), β h * h ⟨j.1, by omega⟩ :=
        (Finset.sum_fiberwise_of_maps_to (fun h hh => Finset.mem_image_of_mem projX hh) _).symm
      rw [hfiber]
      apply Finset.sum_congr rfl
      intro p _
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro h hh
      have hp : projX h = p := (Finset.mem_filter.mp hh).2
      rw [← hp]
    · rintro ⟨a, ha, α, hx⟩
      obtain ⟨za, hza, rfl⟩ := Finset.mem_image.mp ha
      obtain ⟨hza_min, htza⟩ := (hH1_mem za).mp hza
      intro i
      have ha_le : (A *ᵥ fun j => (projX za j : ℤ)) i ≤ b i := by
        have hi := hM_mulVec za i
        rw [hza_min.2.1, Pi.zero_apply, htza] at hi
        simp only [Nat.cast_one, one_mul] at hi
        have hs : (0 : ℤ) ≤ (projS za i : ℤ) := Nat.cast_nonneg _
        linarith
      have hp_le : ∀ p ∈ periods, (A *ᵥ fun j => (p j : ℤ)) i ≤ 0 := by
        intro p hp
        obtain ⟨zp, hzp, rfl⟩ := Finset.mem_image.mp hp
        obtain ⟨hzp_min, htzp⟩ := (hH0_mem zp).mp hzp
        have hi := hM_mulVec zp i
        rw [hzp_min.2.1, Pi.zero_apply, htzp] at hi
        simp only [Nat.cast_zero, zero_mul, sub_zero] at hi
        have hs : (0 : ℤ) ≤ (projS zp i : ℤ) := Nat.cast_nonneg _
        linarith
      have hcalc : (A *ᵥ fun j => (x j : ℤ)) i =
          (A *ᵥ fun j => (projX za j : ℤ)) i +
            ∑ p ∈ periods, (α p : ℤ) * (A *ᵥ fun j => (p j : ℤ)) i := by
        simp only [mulVec, dotProduct]
        have hrow : ∀ j : Fin n, A i j * (x j : ℤ) =
            A i j * (projX za j : ℤ) + ∑ p ∈ periods, (α p : ℤ) * (A i j * (p j : ℤ)) := by
          intro j
          rw [hx j]
          push_cast
          rw [mul_add, Finset.mul_sum]
          congr 1
          exact Finset.sum_congr rfl fun p _ => by ring
        rw [Finset.sum_congr rfl fun j _ => hrow j, Finset.sum_add_distrib, Finset.sum_comm]
        congr 1
        exact Finset.sum_congr rfl fun p _ => by rw [← Finset.mul_sum]
      rw [hcalc]
      have hnonpos : ∑ p ∈ periods, (α p : ℤ) * (A *ᵥ fun j => (p j : ℤ)) i ≤ 0 :=
        Finset.sum_nonpos fun p hp =>
          mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) (hp_le p hp)
      linarith

end

end Papers.arxiv_2311_06582
