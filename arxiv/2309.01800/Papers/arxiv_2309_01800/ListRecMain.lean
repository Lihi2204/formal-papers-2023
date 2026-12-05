module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicolas Resch, Chen Yuan, Yihan Zhang,
   "Tight Bounds on List-Decodable and List-Recoverable Zero-Rate Codes", arXiv:2309.01800 (v1),
   https://arxiv.org/abs/2309.01800. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_01800.Defs
public import Papers.arxiv_2309_01800.SimplexDefs
public import Papers.arxiv_2309_01800.ListRecRadius
public import Papers.arxiv_2309_01800.ListRecConcavity
public import Papers.arxiv_2309_01800.ListRecProps
public import Papers.arxiv_2309_01800.ListRecAbundance

import PaperLib.Combinatorics.Ramsey.HypergraphRamsey
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Data.Fintype.Pi

/-!
# Main `O_{q,ℓ,L}(1 / ε)` Zero-Rate List-Recovery Size Bound

Completes Section 4.4 (`list-rec-end.tex`) and Section 1.1 (`intro.tex`) of `arXiv:2309.01800v1`:

1. **Prefix reduction** (`exists_suffix_subcode_radLRRelaxed`): fixing a common length-`(r * L)`
   prefix clears the LP rounding gap `L / n'`, giving `pStarLR q ℓ L + ε ≤ radLRRelaxed` on
   injective `L`-tuples in the suffix subcode `C₂`.
2. **Biased-subcode impossibility** (`exists_ramsey_radCodeLR_bound`): hypergraph Ramsey theory
   (`Finset.exists_isHypergraphRamsey`) on the joint coloring by maximizing weight `ω ∈ Ω` and
   quantized empirical type cell bounds any `B ⊆ C₂` with `radCodeLR B ℓ ≤ 1 - ℓ / q - δ₁` by a
   constant `N_R` independent of `n'` and `ε`.
3. **Uniform-weight upper bound** (`avg_avgRadLR_uniformDist_le_pStarLR`): for any nonempty code,
   the uniform-tuple expectation of `avgRadLR (uniformDist L)` is at most `pStarLR q ℓ L`.
4. **Main theorem** (`list_recoverable_card_bound`): every
   `(pStarLR q ℓ L + ε, ℓ, L)`-list-recoverable code in `[q]^n` with `q ≥ 3`, `1 ≤ ℓ < q`, `ℓ < L`,
   and `0 < ε ≤ 1` has size `≤ C₀ / ε`.

## Source correspondence

- `list-rec-end.tex`: `\label{thm:list-rec-main}`.
- `intro.tex`: `\label{thm:informal-ub}`.

## Formalization Notes

None (uses `expect_avgRadLR_le_gap_of_radCodeLR` from `ListRecProps.lean` in place of the
false statement `\label{thm:lrconcave}`).
-/

@[expose] public section

open Finset Function

namespace Papers.arxiv_2309_01800

/-! ### 1. Basic Simplex and Tuple-Expectation Helpers -/

section BasicHelpers

private lemma exists_lSet_mem {q ℓ : ℕ} (hℓ : 1 ≤ ℓ) (hℓq : ℓ ≤ q) (a : Fin q) :
    ∃ A : LSet q ℓ, a ∈ A.1 := by
  obtain ⟨S, hS_sub, hS_card⟩ := Finset.exists_subset_card_eq (s := Finset.univ.erase a)
    (n := ℓ - 1) (by
      rw [Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ, Fintype.card_fin]
      omega)
  have haS : a ∉ S := fun ha ↦ Finset.notMem_erase a Finset.univ (hS_sub ha)
  exact ⟨⟨insert a S, by rw [Finset.card_insert_of_notMem haS, hS_card]; omega⟩,
    Finset.mem_insert_self a S⟩

private lemma avgRadLR_nonneg {q n ℓ L : ℕ} (hℓ : 1 ≤ ℓ) (hℓq : ℓ ≤ q) {ω : Fin L → ℝ}
    (hω : ω ∈ Optimization.piStdSimplex (Fin L)) (c : Fin L → Fin n → Fin q) :
    0 ≤ avgRadLR ω (phiLRVec ℓ ∘ c) := by
  obtain ⟨A₀, hA₀⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset (Fin q)))
    (by simpa using hℓq)
  let _ : Nonempty (LSet q ℓ) := ⟨⟨A₀, hA₀.2⟩⟩
  rw [avgRadLR_def]
  refine mul_nonneg (by positivity) (le_csInf (nonempty_simplexBlockSet.image _) ?_)
  rintro _ ⟨y, hy, rfl⟩
  refine Finset.sum_nonneg fun i _ ↦
    mul_nonneg ((Optimization.mem_piStdSimplex_iff.mp hω).nonneg i) ?_
  dsimp only [comp_apply]; rw [dLRSimplexVec_def]
  exact Finset.sum_nonneg fun j _ ↦ by
    rw [phiLRVec_apply]
    exact dLRSimplex_phiLR_nonneg hℓ (c i j) (mem_simplexBlockSet_iff.mp hy j)

private lemma abs_prod_sub_prod_le {ι : Type*} (s : Finset ι) (a b : ι → ℝ)
    (ha : ∀ i ∈ s, 0 ≤ a i ∧ a i ≤ 1) (hb : ∀ i ∈ s, 0 ≤ b i ∧ b i ≤ 1) :
    |∏ i ∈ s, a i - ∏ i ∈ s, b i| ≤ ∑ i ∈ s, |a i - b i| := by
  classical
  suffices h : 0 ≤ ∏ i ∈ s, a i ∧ ∏ i ∈ s, a i ≤ 1 ∧
      |∏ i ∈ s, a i - ∏ i ∈ s, b i| ≤ ∑ i ∈ s, |a i - b i| from h.2.2
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s his ih =>
    have hai := ha i (Finset.mem_insert_self i s)
    have hbi := hb i (Finset.mem_insert_self i s)
    obtain ⟨hnn, hle, hih⟩ := ih (fun j hj ↦ ha j (Finset.mem_insert_of_mem hj))
      (fun j hj ↦ hb j (Finset.mem_insert_of_mem hj))
    rw [Finset.prod_insert his, Finset.prod_insert his, Finset.sum_insert his]
    refine ⟨mul_nonneg hai.1 hnn, (mul_le_mul_of_nonneg_right hai.2 hnn).trans (by linarith), ?_⟩
    rw [show a i * ∏ j ∈ s, a j - b i * ∏ j ∈ s, b j =
      (a i - b i) * ∏ j ∈ s, a j + b i * (∏ j ∈ s, a j - ∏ j ∈ s, b j) by ring]
    exact (abs_add_le _ _).trans (by
      rw [abs_mul, abs_mul]
      calc |a i - b i| * |∏ j ∈ s, a j| + |b i| * |∏ j ∈ s, a j - ∏ j ∈ s, b j|
          ≤ |a i - b i| * 1 + 1 * ∑ j ∈ s, |a j - b j| := add_le_add
              (mul_le_mul_of_nonneg_left (abs_le.mpr ⟨by linarith, hle⟩) (abs_nonneg _))
              (mul_le_mul (abs_le.mpr ⟨by linarith, hbi.2⟩) hih (abs_nonneg _) (by positivity))
        _ = |a i - b i| + ∑ j ∈ s, |a j - b j| := by ring)

private lemma tupleType_bounds {q n L : ℕ} (hn : 0 < n) (c : Fin L → Fin n → Fin q)
    (u : Fin L → Fin q) : 0 ≤ tupleType c u ∧ tupleType c u ≤ 1 := by
  rw [tupleType_def]; refine ⟨by positivity, ?_⟩
  rw [inv_mul_eq_div, div_le_one (Nat.cast_pos.mpr hn)]
  exact_mod_cast (Finset.card_filter_le Finset.univ _).trans_eq (Finset.card_fin n)

private lemma maxOmegaLR_bounds {q ℓ L : ℕ} (hℓq : ℓ ≤ q) {ω : Fin L → ℝ}
    (hω : ω ∈ Optimization.piStdSimplex (Fin L)) (x : Fin L → Fin q) :
    0 ≤ maxOmegaLR ℓ ω x ∧ maxOmegaLR ℓ ω x ≤ 1 := by
  obtain ⟨A₀, hA₀⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset (Fin q)))
    (by simpa using hℓq)
  let _ : Nonempty (LSet q ℓ) := ⟨⟨A₀, hA₀.2⟩⟩
  have hωp := Optimization.mem_piStdSimplex_iff.mp hω
  rw [maxOmegaLR_def]; simp only [hℓq, ↓reduceDIte]
  exact ⟨(Finset.sum_nonneg fun i _ ↦ by split_ifs <;> [exact hωp.nonneg i; exact le_rfl]).trans
      (Finset.le_sup' (f := fun A : LSet q ℓ ↦ ∑ i : Fin L, if x i ∈ A.1 then ω i else 0)
        (Finset.mem_univ ⟨A₀, hA₀.2⟩)),
    Finset.sup'_le _ _ fun A _ ↦ (Finset.sum_le_sum fun i _ ↦ by
      split_ifs <;> [exact le_rfl; exact hωp.nonneg i]).trans_eq hωp.sum_eq_one⟩

private lemma expect_tuple_avgRadLR_eq {q n' ℓ L : ℕ} {α : Type*} [Fintype α] [Nonempty α]
    (hℓ : 1 ≤ ℓ) (hℓq : ℓ ≤ q) (hn' : 0 < n') {ω : Fin L → ℝ}
    (hω : ω ∈ Optimization.piStdSimplex (Fin L)) (w : Fin L → α → Fin n' → Fin q) :
    (Fintype.card α : ℝ)⁻¹ ^ L * ∑ k : Fin L → α,
        avgRadLR ω (phiLRVec ℓ ∘ fun r ↦ w r (k r)) =
      (n' : ℝ)⁻¹ * ∑ j : Fin n', (1 - ∑ u : Fin L → Fin q,
        (∏ r : Fin L, (Fintype.card α : ℝ)⁻¹ *
          ((Finset.univ.filter fun a : α ↦ w r a j = u r).card : ℝ)) *
            maxOmegaLR ℓ ω u) := by
  classical
  have hα_pos : (0 : ℝ) < Fintype.card α := Nat.cast_pos.mpr Fintype.card_pos
  have hn'_pos : (0 : ℝ) < n' := Nat.cast_pos.mpr hn'
  have hcol : ∀ j : Fin n',
      (Fintype.card α : ℝ)⁻¹ ^ L * ∑ k : Fin L → α, maxOmegaLR ℓ ω (fun r ↦ w r (k r) j) =
        ∑ u : Fin L → Fin q, (∏ r : Fin L, (Fintype.card α : ℝ)⁻¹ *
          ((Finset.univ.filter fun a : α ↦ w r a j = u r).card : ℝ)) *
            maxOmegaLR ℓ ω u := fun j ↦ by
    have hfib := Finset.sum_fiberwise (Finset.univ : Finset (Fin L → α))
      (fun k r ↦ w r (k r) j) (fun k ↦ maxOmegaLR ℓ ω (fun r ↦ w r (k r) j))
    rw [← hfib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [Finset.sum_congr rfl (fun k hk ↦ by rw [(Finset.mem_filter.mp hk).2]),
      Finset.sum_const, nsmul_eq_mul, ← mul_assoc]; congr 1
    let e : {k : Fin L → α // (fun r ↦ w r (k r) j) = u} ≃
        ∀ r : Fin L, {a : α // a ∈ Finset.univ.filter fun a' : α ↦ w r a' j = u r} :=
      { toFun := fun k r ↦ ⟨k.1 r, Finset.mem_filter.mpr ⟨Finset.mem_univ _, congrFun k.2 r⟩⟩
        invFun := fun f ↦ ⟨fun r ↦ (f r).1, funext fun r ↦ (Finset.mem_filter.mp (f r).2).2⟩
        left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
    have hcard :
        ((Finset.univ.filter fun k : Fin L → α ↦ (fun r ↦ w r (k r) j) = u).card : ℝ) =
          ∏ r : Fin L, ((Finset.univ.filter fun a : α ↦ w r a j = u r).card : ℝ) := by
      exact_mod_cast (by
        rw [← Fintype.card_subtype, Fintype.card_congr e, Fintype.card_pi]
        exact Finset.prod_congr rfl fun r _ ↦ Fintype.card_coe _)
    rw [hcard, show (Fintype.card α : ℝ)⁻¹ ^ L = ∏ _r : Fin L, (Fintype.card α : ℝ)⁻¹ by simp,
      ← Finset.prod_mul_distrib]
  calc (Fintype.card α : ℝ)⁻¹ ^ L *
          ∑ k : Fin L → α, avgRadLR ω (phiLRVec ℓ ∘ fun r ↦ w r (k r))
      = (Fintype.card α : ℝ)⁻¹ ^ L * ((Fintype.card α : ℝ) ^ L -
          (n' : ℝ)⁻¹ * ∑ j : Fin n',
            ∑ k : Fin L → α, maxOmegaLR ℓ ω (fun r ↦ w r (k r) j)) := by
          rw [Finset.sum_congr rfl fun k _ ↦ avgRadLR_eq_sum_sub_maxOmegaLR hℓ hℓq hn' hω _,
            Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
            Fintype.card_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            mul_one, Nat.cast_pow, Finset.sum_comm (s := Finset.univ) (t := Finset.univ)]
    _ = 1 - (n' : ℝ)⁻¹ * ∑ j : Fin n', ((Fintype.card α : ℝ)⁻¹ ^ L *
          ∑ k : Fin L → α, maxOmegaLR ℓ ω (fun r ↦ w r (k r) j)) := by
          rw [mul_sub, inv_pow, inv_mul_cancel₀ (pow_ne_zero L hα_pos.ne')]
          refine congrArg (1 - ·) ?_; rw [← mul_assoc, Finset.mul_sum, Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ ↦ by ring
    _ = _ := by simp_rw [hcol, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, mul_one, mul_sub, inv_mul_cancel₀ hn'_pos.ne']

end BasicHelpers

/-! ### 2. Prefix Reduction (`exists_suffix_subcode_radLRRelaxed`) -/

section PrefixReduction

/-- Fixing a common length-`(r * L)` prefix yields a suffix subcode `C₂ ⊆ [q]^(n - r * L)` with
`|C| ≤ q ^ (r * L) * |C₂|` whose injective `L`-tuples satisfy `pStarLR q ℓ L + ε ≤ radLRRelaxed`.
-/
theorem exists_suffix_subcode_radLRRelaxed {q ℓ L r n : ℕ} (hℓ : 1 ≤ ℓ) (hℓq : ℓ < q)
    (hL : ℓ < L) (hn : r * L < n) {C : Finset (Fin n → Fin q)} {ε : ℝ} (hε : 0 < ε)
    (hr : 1 ≤ (r : ℝ) * pStarLR q ℓ L)
    (hLR : IsListRecoverable C (pStarLR q ℓ L + ε) ℓ L) :
    ∃ C₂ : Finset (Fin (n - r * L) → Fin q),
      (C.card : ℝ) ≤ (q : ℝ) ^ (r * L) * (C₂.card : ℝ) ∧
        ∀ t : Fin L → Fin (n - r * L) → Fin q,
          Function.Injective t → (∀ i, t i ∈ C₂) →
            pStarLR q ℓ L + ε ≤ radLRRelaxed (phiLRVec ℓ ∘ t) := by
  classical
  have hq : 0 < q := by omega
  let pref : (Fin n → Fin q) → (Fin (r * L) → Fin q) := fun c j ↦ c ⟨j.1, lt_of_lt_of_le j.2 hn.le⟩
  let suf : (Fin n → Fin q) → (Fin (n - r * L) → Fin q) := fun c j ↦ c ⟨r * L + j.1, by omega⟩
  have hfib : C.card = ∑ p : Fin (r * L) → Fin q, (C.filter fun c ↦ pref c = p).card :=
    Finset.card_eq_sum_card_fiberwise (f := pref) (s := C) (t := Finset.univ) fun _ _ ↦ mem_univ _
  obtain ⟨p₀, _, hp₀_max⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin (r * L) → Fin q))
    (fun p ↦ (C.filter fun c ↦ pref c = p).card) ⟨fun _ ↦ ⟨0, hq⟩, Finset.mem_univ _⟩
  let C₁ : Finset (Fin n → Fin q) := C.filter fun c ↦ pref c = p₀
  have hC₁_ge : C.card ≤ q ^ (r * L) * C₁.card := hfib.trans_le
    ((Finset.sum_le_sum fun p _ ↦ hp₀_max p (Finset.mem_univ p)).trans_eq (by simp [C₁]))
  let C₂ : Finset (Fin (n - r * L) → Fin q) := C₁.image suf
  have hsuf_inj : Set.InjOn suf (C₁ : Set (Fin n → Fin q)) := fun c₁ hc₁ c₂ hc₂ heq ↦ funext fun j ↦
    if hj : j.1 < r * L then (congrFun (Finset.mem_filter.mp hc₁).2 ⟨j.1, hj⟩).trans
      (congrFun (Finset.mem_filter.mp hc₂).2 ⟨j.1, hj⟩).symm
    else by
      have hidx : (⟨r * L + (j.1 - r * L), by omega⟩ : Fin n) = j := Fin.ext (by dsimp; omega)
      simpa [suf, hidx] using congrFun heq ⟨j.1 - r * L, by omega⟩
  refine ⟨C₂, by exact_mod_cast (Finset.card_image_of_injOn hsuf_inj).symm ▸ hC₁_ge,
    fun t ht_inj ht_mem ↦ ?_⟩
  let c : Fin L → Fin n → Fin q := fun i j ↦
    if hj : j.1 < r * L then p₀ ⟨j.1, hj⟩ else t i ⟨j.1 - r * L, by omega⟩
  have hc_inj : Function.Injective c := fun i₁ i₂ h12 ↦ ht_inj (funext fun k ↦ by
    have hk1 : ¬ r * L + k.1 < r * L := by omega
    have hval := congrFun h12 ⟨r * L + k.1, by omega⟩
    dsimp only [c] at hval; simpa only [hk1, ↓reduceDIte, Nat.add_sub_cancel_left] using hval)
  have hc_mem : ∀ i : Fin L, c i ∈ C := fun i ↦ by
    obtain ⟨w, hwC₁, hwsuf⟩ := Finset.mem_image.mp (ht_mem i)
    have hcw : c i = w := funext fun j ↦ by
      dsimp only [c]; split_ifs with hj
      · exact (congrFun (Finset.mem_filter.mp hwC₁).2 ⟨j.1, hj⟩).symm
      · have hidx : (⟨r * L + (j.1 - r * L), by omega⟩ : Fin n) = j := Fin.ext (by dsimp; omega)
        simpa [suf, hidx] using (congrFun hwsuf ⟨j.1 - r * L, by omega⟩).symm
    exact hcw ▸ (Finset.mem_filter.mp hwC₁).1
  have hrad_c : pStarLR q ℓ L + ε < radLR (ℓ := ℓ) c :=
    (isListRecoverable_iff_lt_radLR hℓq.le (by omega)
      (add_pos (pStarLR_pos hℓ hℓq hL) hε).le).mp hLR c hc_inj hc_mem
  obtain ⟨Y', hY'⟩ := exists_natRadLR_center hℓq.le t
  let P₀ : Fin (r * L) → LSet q ℓ := fun k ↦ (exists_lSet_mem hℓ hℓq.le (p₀ k)).choose
  have hP₀ : ∀ k : Fin (r * L), p₀ k ∈ (P₀ k).1 :=
    fun k ↦ (exists_lSet_mem hℓ hℓq.le (p₀ k)).choose_spec
  let Y : Fin n → LSet q ℓ := fun j ↦
    if hj : j.1 < r * L then P₀ ⟨j.1, hj⟩ else Y' ⟨j.1 - r * L, by omega⟩
  have hnat_le : natRadLR (ℓ := ℓ) c ≤ natRadLR (ℓ := ℓ) t := (natRadLR_le_iff hℓq.le).mpr
    ⟨Y, fun i ↦ by
      refine le_trans ?_ (hY' i); rw [distLR_def, distLR_def]
      refine Finset.card_le_card_of_injOn (fun j ↦ ⟨j.1 - r * L, by omega⟩) (fun j hj ↦ ?_)
        fun j₁ hj₁ j₂ hj₂ heq ↦ ?_
      · have hne : c i j ∉ (Y j).1 := (Finset.mem_filter.mp hj).2
        have hj_ge : ¬ j.1 < r * L := fun hlt ↦ hne (by simp [c, Y, hlt, hP₀])
        exact Finset.mem_coe.mpr (Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, by simpa [c, Y, hj_ge] using hne⟩)
      · have h1 : r * L ≤ j₁.1 := Nat.not_lt.mp fun hlt ↦
          (Finset.mem_filter.mp (Finset.mem_coe.mp hj₁)).2 (by simp [c, Y, hlt, hP₀])
        have h2 : r * L ≤ j₂.1 := Nat.not_lt.mp fun hlt ↦
          (Finset.mem_filter.mp (Finset.mem_coe.mp hj₂)).2 (by simp [c, Y, hlt, hP₀])
        simp only [Fin.mk.injEq] at heq; exact Fin.ext (by omega)⟩
  let n' := n - r * L; have hn'pos : (0 : ℝ) < n' := Nat.cast_pos.mpr (by omega)
  rw [radLR_def, lt_div_iff₀ (Nat.cast_pos.mpr (by omega : 0 < n)), mul_comm] at hrad_c
  have hnat_mul : (n : ℝ) * (pStarLR q ℓ L + ε) < (natRadLR (ℓ := ℓ) t : ℝ) :=
    hrad_c.trans_le (Nat.cast_le.mpr hnat_le)
  have hn_eq : (n : ℝ) = (n' : ℝ) + (r : ℝ) * (L : ℝ) :=
    by exact_mod_cast (by omega : n = n' + r * L)
  have hL_le : (L : ℝ) ≤ (r : ℝ) * (L : ℝ) * (pStarLR q ℓ L + ε) :=
    calc (L : ℝ) ≤ (L : ℝ) * ((r : ℝ) * pStarLR q ℓ L) :=
        le_mul_of_one_le_right (Nat.cast_nonneg L) hr
      _ ≤ (L : ℝ) * ((r : ℝ) * (pStarLR q ℓ L + ε)) := mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg r)) (Nat.cast_nonneg L)
      _ = (r : ℝ) * (L : ℝ) * (pStarLR q ℓ L + ε) := by ring
  have hrad_t : pStarLR q ℓ L + ε + (L : ℝ) / (n' : ℝ) < radLR (ℓ := ℓ) t := by
    rw [radLR_def, lt_div_iff₀ hn'pos, mul_comm, mul_add, mul_div_cancel₀ _ hn'pos.ne']
    rw [hn_eq] at hnat_mul; linarith
  linarith [radLR_le_radLRRelaxed_add hℓ hℓq.le t]

end PrefixReduction

/-! ### 3. Ramsey + Block-Variance Bound on Biased Subcodes -/

section RamseyBlockVariance

private lemma quant_diff_le_inv {M_grid : ℕ} (hM : 1 ≤ M_grid) {x : ℝ} (hx0 : 0 ≤ x)
    (hx1 : x ≤ 1) :
    let qx : ℕ := min M_grid ⌊(M_grid : ℝ) * x⌋₊
    ((qx : ℝ) / (M_grid : ℝ)) ≤ x ∧ x ≤ ((qx : ℝ) / (M_grid : ℝ)) + (M_grid : ℝ)⁻¹ := by
  intro qx; have hMpos : (0 : ℝ) < M_grid := Nat.cast_pos.mpr hM
  have hfl_lt : ⌊(M_grid : ℝ) * x⌋₊ < M_grid + 1 := by
    rw [Nat.floor_lt (mul_nonneg hMpos.le hx0), Nat.cast_add, Nat.cast_one]
    linarith [show (M_grid : ℝ) * x ≤ (M_grid : ℝ) by nlinarith]
  rw [show qx = ⌊(M_grid : ℝ) * x⌋₊ from min_eq_right (Nat.lt_succ_iff.mp hfl_lt)]
  have hlo : (⌊(M_grid : ℝ) * x⌋₊ : ℝ) ≤ (M_grid : ℝ) * x := Nat.floor_le (mul_nonneg hMpos.le hx0)
  have hhi : (M_grid : ℝ) * x < (⌊(M_grid : ℝ) * x⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
  refine ⟨(div_le_iff₀ hMpos).mpr (by linarith), ?_⟩
  rw [inv_eq_one_div, ← add_div, le_div_iff₀ hMpos]; nlinarith

private lemma ramsey_block_variance_contradiction_lr {q ℓ L n' m M_grid : ℕ}
    (hℓ : 1 ≤ ℓ) (hℓq : ℓ < q) (hL : ℓ < L) (hn' : 0 < n') (hm : 1 ≤ m) (hM : 1 ≤ M_grid)
    {B : Finset (Fin n' → Fin q)} {ω₀ : Fin L → ℝ}
    (hω₀ : ω₀ ∈ Optimization.piStdSimplex (Fin L)) {δ₁ : ℝ} (hδ₁_pos : 0 < δ₁)
    (hδ₁_le : δ₁ ≤ 1 - (ℓ : ℝ) / (q : ℝ)) (hrad_B : radCodeLR B ℓ ≤ 1 - (ℓ : ℝ) / (q : ℝ) - δ₁)
    (v : Fin (L * m + L) → Fin n' → Fin q) (hv_inj : Function.Injective v)
    (hv_mem : ∀ i, v i ∈ B) (ν₀ : (Fin L → Fin q) → ℝ) (hν₀_nn : ∀ u, 0 ≤ ν₀ u)
    (hmono_rad : ∀ idx : Fin L → Fin (L * m + L), StrictMono idx →
      pStarLR q ℓ L ≤ avgRadLR ω₀ (phiLRVec ℓ ∘ (v ∘ idx)))
    (hmono_typ : ∀ idx : Fin L → Fin (L * m + L), StrictMono idx → ∀ u : Fin L → Fin q,
      ν₀ u ≤ tupleType (v ∘ idx) u ∧ tupleType (v ∘ idx) u ≤ ν₀ u + (M_grid : ℝ)⁻¹)
    (hgap : ((q : ℝ) ^ L * (L : ℝ)) ^ 2 * (2 / (m : ℝ) + 4 * (q : ℝ) ^ L * (M_grid : ℝ)⁻¹) <
      ((δ₁ / 2) *
        (pStarLR q ℓ L - fLR ℓ (Pqlp q ℓ ((ℓ : ℝ) / (q : ℝ) + δ₁ / 2)) (uniformDist L))) ^ 2) :
    False := by
  classical
  have hL2 : 2 ≤ L := by omega
  have : NeZero q := ⟨by omega⟩; have : NeZero L := ⟨by omega⟩
  have hmpos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hn'pos : (0 : ℝ) < n' := Nat.cast_pos.mpr hn'
  let ε₁ : ℝ := (M_grid : ℝ)⁻¹; let I₀ : Fin L := ⟨0, by omega⟩; let I₁ : Fin L := ⟨1, hL2⟩
  let G : Fin L → Fin m → Fin (L * m + L) :=
    fun r k ↦ ⟨r.1 * m + k.1, by nlinarith [r.isLt, k.isLt]⟩
  let f : Fin L → Fin q → Fin n' → ℝ := fun r a j ↦
    (m : ℝ)⁻¹ * ((Finset.univ.filter fun k : Fin m ↦ v (G r k) j = a).card : ℝ)
  let pairAgree : Fin (L * m + L) → Fin (L * m + L) → Fin q → ℝ := fun x y a ↦
    (n' : ℝ)⁻¹ * ((Finset.univ.filter fun j : Fin n' ↦ v x j = a ∧ v y j = a).card : ℝ)
  let p_aa : Fin q → ℝ := fun a ↦
    ∑ u ∈ Finset.univ.filter (fun u : Fin L → Fin q ↦ u I₀ = a ∧ u I₁ = a), ν₀ u
  have hp_aa_nn : ∀ a : Fin q, 0 ≤ p_aa a := fun a ↦ Finset.sum_nonneg fun u _ ↦ hν₀_nn u
  have hpair_lt : ∀ (x y : Fin (L * m + L)) (hxy : x < y) (hy : y.1 < L * m) (a : Fin q),
      p_aa a ≤ pairAgree x y a ∧ pairAgree x y a ≤ p_aa a + (q : ℝ) ^ L * ε₁ := by
    intro x y hxy hy a
    let pad : Fin L → Fin (L * m + L) := fun i ↦
      if i.1 = 0 then x else if i.1 = 1 then y else ⟨L * m + i.1, by omega⟩
    have hpad_strict : StrictMono pad := fun i j hij ↦ by
      change (pad i).1 < (pad j).1; dsimp only [pad]
      have hxy' : x.1 < y.1 := hxy; have hij' : i.1 < j.1 := hij
      split_ifs <;> (try dsimp) <;> omega
    have hpad0 : pad I₀ = x := by simp [pad, I₀]
    have hpad1 : pad I₁ = y := by simp [pad, I₁]
    let F : Finset (Fin L → Fin q) := Finset.univ.filter fun u ↦ u I₀ = a ∧ u I₁ = a
    have hsum_pair : ∑ u ∈ F, tupleType (v ∘ pad) u = pairAgree x y a := by
      simp_rw [tupleType_def, ← Finset.mul_sum, pairAgree]; congr 1; norm_cast
      have hcard_eq : (Finset.univ.filter fun j : Fin n' ↦ v x j = a ∧ v y j = a) =
          F.biUnion (fun u ↦ Finset.univ.filter fun j : Fin n' ↦ (fun i ↦ (v ∘ pad) i j) = u) := by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, F]
        refine ⟨fun h ↦ ⟨fun i ↦ (v ∘ pad) i j, ⟨by simpa [hpad0] using h.1,
          by simpa [hpad1] using h.2⟩, rfl⟩, fun ⟨u, ⟨h0, h1⟩, hj⟩ ↦
          ⟨by simpa [hpad0] using (congrFun hj I₀).trans h0,
           by simpa [hpad1] using (congrFun hj I₁).trans h1⟩⟩
      rw [hcard_eq, Finset.card_biUnion]
      exact fun u₁ _ u₂ _ hne ↦ Finset.disjoint_left.mpr fun j hj₁ hj₂ ↦
        hne ((Finset.mem_filter.mp hj₁).2.symm.trans (Finset.mem_filter.mp hj₂).2)
    have hF_mul : (F.card : ℝ) * ε₁ ≤ (q : ℝ) ^ L * ε₁ := mul_le_mul_of_nonneg_right
      (by exact_mod_cast (Finset.card_le_univ F).trans_eq (by simp)) (by positivity)
    have hhi := hsum_pair ▸ Finset.sum_le_sum fun u (_ : u ∈ F) ↦ (hmono_typ pad hpad_strict u).2
    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul] at hhi
    exact ⟨(Finset.sum_le_sum fun u (_ : u ∈ F) ↦ (hmono_typ pad hpad_strict u).1).trans_eq
      hsum_pair, by linarith⟩
  have hpair_ne : ∀ (x y : Fin (L * m + L)) (hne : x ≠ y) (hx : x.1 < L * m) (hy : y.1 < L * m)
      (a : Fin q), p_aa a ≤ pairAgree x y a ∧ pairAgree x y a ≤ p_aa a + (q : ℝ) ^ L * ε₁ := by
    intro x y hne hx hy a; rcases lt_or_gt_of_ne hne with hxy | hyx
    · exact hpair_lt x y hxy hy a
    · rw [show pairAgree x y a = pairAgree y x a by simp only [pairAgree, and_comm]]
      exact hpair_lt y x hyx hx a
  have hprod_avg : ∀ (r s : Fin L) (a : Fin q),
      (n' : ℝ)⁻¹ * ∑ j : Fin n', f r a j * f s a j =
        (m : ℝ)⁻¹ ^ 2 * ∑ k₁ : Fin m, ∑ k₂ : Fin m, pairAgree (G r k₁) (G s k₂) a := by
    intro r s a
    have hpt : ∀ j : Fin n', f r a j * f s a j = (m : ℝ)⁻¹ ^ 2 * ∑ k₁ : Fin m, ∑ k₂ : Fin m,
        if v (G r k₁) j = a ∧ v (G s k₂) j = a then (1 : ℝ) else 0 := fun j ↦ by
      simp only [f, Finset.card_filter, Nat.cast_sum]
      rw [mul_mul_mul_comm, ← sq, Finset.sum_mul_sum]
      refine congrArg ((m : ℝ)⁻¹ ^ 2 * ·) (Finset.sum_congr rfl fun k₁ _ ↦
        Finset.sum_congr rfl fun k₂ _ ↦ by
          by_cases h1 : v (G r k₁) j = a <;> by_cases h2 : v (G s k₂) j = a <;> simp [h1, h2])
    simp_rw [hpt, ← Finset.mul_sum]
    rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ), mul_left_comm, Finset.mul_sum]
    refine congrArg ((m : ℝ)⁻¹ ^ 2 * ·) (Finset.sum_congr rfl fun k₁ _ ↦ ?_)
    rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ), Finset.mul_sum]
    exact Finset.sum_congr rfl fun k₂ _ ↦ by
      simp only [pairAgree, Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one,
        Nat.cast_zero]
  have hdiag_up : ∀ (r : Fin L) (a : Fin q),
      (n' : ℝ)⁻¹ * ∑ j : Fin n', f r a j * f r a j ≤ (m : ℝ)⁻¹ + p_aa a + (q : ℝ) ^ L * ε₁ := by
    intro r a; rw [hprod_avg r r a]
    have hpt : ∀ k₁ k₂ : Fin m, pairAgree (G r k₁) (G r k₂) a ≤
        (if k₁ = k₂ then (1 : ℝ) else 0) + (p_aa a + (q : ℝ) ^ L * ε₁) := fun k₁ k₂ ↦ by
      by_cases hk : k₁ = k₂
      · subst hk; simp only [↓reduceIte]
        have hc : pairAgree (G r k₁) (G r k₁) a ≤ 1 := by
          dsimp only [pairAgree]; rw [inv_mul_eq_div, div_le_one hn'pos]
          exact_mod_cast (Finset.card_filter_le Finset.univ _).trans_eq (Finset.card_fin n')
        linarith [hp_aa_nn a, show (0 : ℝ) ≤ (q : ℝ) ^ L * ε₁ by positivity]
      · simp only [hk, ↓reduceIte, zero_add]
        have hneG : G r k₁ ≠ G r k₂ :=
          fun h ↦ hk (Fin.ext (by have hv := congrArg Fin.val h; dsimp [G] at hv; omega))
        exact (hpair_ne _ _ hneG (by dsimp [G]; nlinarith [r.isLt, k₁.isLt])
          (by dsimp [G]; nlinarith [r.isLt, k₂.isLt]) a).2
    have h1 : ∑ k₁ : Fin m, ∑ k₂ : Fin m,
        ((if k₁ = k₂ then (1 : ℝ) else 0) + (p_aa a + (q : ℝ) ^ L * ε₁)) =
        (m : ℝ) + (m : ℝ) ^ 2 * (p_aa a + (q : ℝ) ^ L * ε₁) := by
      have hdiag : ∑ k₁ : Fin m, ∑ k₂ : Fin m, (if k₁ = k₂ then (1 : ℝ) else 0) = (m : ℝ) := by
        simp
      rw [Finset.sum_congr rfl (fun _ _ ↦ Finset.sum_add_distrib), Finset.sum_add_distrib, hdiag]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
    exact (mul_le_mul_of_nonneg_left ((Finset.sum_le_sum fun k₁ _ ↦
      Finset.sum_le_sum fun k₂ _ ↦ hpt k₁ k₂).trans_eq h1) (by positivity)).trans_eq
      (by field_simp [hmpos.ne']; ring)
  have hcross_lo : ∀ (r : Fin L) (hr0 : r ≠ 0) (a : Fin q),
      p_aa a ≤ (n' : ℝ)⁻¹ * ∑ j : Fin n', f r a j * f 0 a j := fun r hr0 a ↦ by
    rw [hprod_avg r 0 a]
    have hconst : (m : ℝ) ^ 2 * p_aa a = ∑ _k₁ : Fin m, ∑ _k₂ : Fin m, p_aa a := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
    have hsum_ge := hconst.trans_le (Finset.sum_le_sum fun k₁ _ ↦ Finset.sum_le_sum fun k₂ _ ↦ by
      have hr1 : 1 ≤ r.1 := Nat.pos_of_ne_zero fun h ↦ hr0 (Fin.ext h)
      have hneG : G r k₁ ≠ G 0 k₂ := fun h ↦ by
        have hv := congrArg Fin.val h; dsimp [G] at hv
        have : 1 * m ≤ r.1 * m := Nat.mul_le_mul_right m hr1; have hk₂ := k₂.isLt; omega
      exact (hpair_ne _ _ hneG (by dsimp [G]; nlinarith [r.isLt, k₁.isLt])
        (by dsimp [G]; nlinarith [k₂.isLt]) a).1)
    exact (le_of_eq (by field_simp [hmpos.ne'])).trans
      (mul_le_mul_of_nonneg_left hsum_ge (by positivity : (0 : ℝ) ≤ (m : ℝ)⁻¹ ^ 2))
  have hvar_le : ∀ (r : Fin L) (a : Fin q),
      ∑ j : Fin n', (f 0 a j - f r a j) ^ 2 ≤ (n' : ℝ) * (2 / (m : ℝ) + 4 * (q : ℝ) ^ L * ε₁) := by
    intro r a
    have hbound : (n' : ℝ)⁻¹ * ∑ j : Fin n', (f 0 a j - f r a j) ^ 2 ≤
        2 / (m : ℝ) + 4 * (q : ℝ) ^ L * ε₁ := by
      by_cases hr0 : r = 0
      · subst hr0
        simp only [sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
          Finset.sum_const_zero, mul_zero]
        positivity
      · have hsq : ∑ j : Fin n', (f 0 a j - f r a j) ^ 2 =
            ∑ j : Fin n', f 0 a j * f 0 a j + ∑ j : Fin n', f r a j * f r a j -
            2 * ∑ j : Fin n', f r a j * f 0 a j := by
          rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun j _ ↦ by ring
        rw [show (n' : ℝ)⁻¹ * ∑ j : Fin n', (f 0 a j - f r a j) ^ 2 =
            (n' : ℝ)⁻¹ * ∑ j : Fin n', f 0 a j * f 0 a j +
            (n' : ℝ)⁻¹ * ∑ j : Fin n', f r a j * f r a j -
            2 * ((n' : ℝ)⁻¹ * ∑ j : Fin n', f r a j * f 0 a j) by rw [hsq]; ring]
        linarith [hdiag_up 0 a, hdiag_up r a, hcross_lo r hr0 a,
          show (0 : ℝ) ≤ (q : ℝ) ^ L * ε₁ by positivity,
          show (m : ℝ)⁻¹ + (m : ℝ)⁻¹ = 2 / (m : ℝ) from by ring]
    exact (le_of_eq (by field_simp [hn'pos.ne'])).trans
      (mul_le_mul_of_nonneg_left hbound hn'pos.le)
  let LHS : ℝ :=
    (m : ℝ)⁻¹ ^ L * ∑ k : Fin L → Fin m, avgRadLR ω₀ (phiLRVec ℓ ∘ fun r ↦ v (G r (k r)))
  let RHS : ℝ :=
    (m : ℝ)⁻¹ ^ L * ∑ k : Fin L → Fin m, avgRadLR ω₀ (phiLRVec ℓ ∘ fun r ↦ v (G 0 (k r)))
  have hLHS_ge : pStarLR q ℓ L ≤ LHS := by
    have hpt : ∀ k : Fin L → Fin m,
        pStarLR q ℓ L ≤ avgRadLR ω₀ (phiLRVec ℓ ∘ fun r ↦ v (G r (k r))) := fun k ↦
      hmono_rad (fun r ↦ G r (k r)) fun r₁ r₂ hr12 ↦ by
        change (G r₁ (k r₁)).1 < (G r₂ (k r₂)).1; dsimp only [G]
        have hmul := Nat.mul_le_mul_right m hr12; rw [Nat.succ_mul] at hmul
        have := (k r₁).isLt; omega
    have hsum := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin L → Fin m))) fun k _ ↦ hpt k
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_pi, Fintype.card_fin, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow] at hsum
    exact le_trans (le_of_eq (by
        rw [inv_pow, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero L hmpos.ne'), one_mul]))
      (mul_le_mul_of_nonneg_left hsum (by positivity))
  let Δ : ℝ := (δ₁ / 2) *
    (pStarLR q ℓ L - fLR ℓ (Pqlp q ℓ ((ℓ : ℝ) / (q : ℝ) + δ₁ / 2)) (uniformDist L))
  have hG₀_bd : 0 < Δ ∧ RHS ≤ pStarLR q ℓ L - Δ := by
    let G₀ : Finset (Fin n' → Fin q) := Finset.univ.image fun k : Fin m ↦ v (G 0 k)
    have hG₀_inj : Function.Injective (fun k : Fin m ↦ v (G 0 k)) := fun k₁ k₂ h12 ↦
      Fin.ext (by have hv := congrArg Fin.val (hv_inj h12); dsimp [G] at hv; omega)
    let eG₀ : Fin m ≃ ↥G₀ := Equiv.ofBijective
      (fun k ↦ ⟨v (G 0 k), Finset.mem_image_of_mem _ (Finset.mem_univ k)⟩)
      ⟨fun _ _ h ↦ hG₀_inj (congrArg Subtype.val h),
        fun ⟨_, hw⟩ ↦ let ⟨k, _, hk⟩ := Finset.mem_image.mp hw; ⟨k, Subtype.ext hk⟩⟩
    have hsum_eq : RHS = (G₀.card : ℝ)⁻¹ ^ L *
        ∑ c : Fin L → ↥G₀, avgRadLR ω₀ (phiLRVec ℓ ∘ (fun r ↦ (c r).1)) := by
      dsimp only [RHS]; rw [(Finset.card_image_of_injective _ hG₀_inj).trans (Finset.card_fin m)]
      exact congrArg ((m : ℝ)⁻¹ ^ L * ·) (Fintype.sum_equiv (Equiv.piCongrRight fun _ ↦ eG₀)
        (fun k ↦ avgRadLR ω₀ (phiLRVec ℓ ∘ fun r ↦ v (G 0 (k r))))
        (fun c ↦ avgRadLR ω₀ (phiLRVec ℓ ∘ fun r ↦ (c r).1)) fun _ ↦ rfl)
    rw [hsum_eq]
    exact expect_avgRadLR_le_gap_of_radCodeLR hℓ hℓq hL hn' G₀
      ⟨v (G 0 ⟨0, hm⟩), Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩ hω₀ hδ₁_pos hδ₁_le
      ((radCodeLR_subset hℓq.le fun _ hw ↦
        let ⟨_, _, hk⟩ := Finset.mem_image.mp hw; hk ▸ hv_mem _).trans hrad_B)
  have hΔ_pos : 0 < Δ := hG₀_bd.1
  have hm_nonempty : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  have hLHS_eq := expect_tuple_avgRadLR_eq hℓ hℓq.le hn' hω₀ (fun (r : Fin L) k ↦ v (G r k))
  have hRHS_eq := expect_tuple_avgRadLR_eq hℓ hℓq.le hn' hω₀ (fun (_ : Fin L) k ↦ v (G 0 k))
  simp only [Fintype.card_fin] at hLHS_eq hRHS_eq
  have hdiff_eq : LHS - RHS = (n' : ℝ)⁻¹ * ∑ j : Fin n', ∑ u : Fin L → Fin q,
      (∏ r : Fin L, f 0 (u r) j - ∏ r : Fin L, f r (u r) j) * maxOmegaLR ℓ ω₀ u := by
    dsimp only [LHS, RHS]; rw [hLHS_eq, hRHS_eq, ← mul_sub, ← Finset.sum_sub_distrib]
    refine congrArg ((n' : ℝ)⁻¹ * ·) (Finset.sum_congr rfl fun j _ ↦ ?_)
    rw [sub_sub_sub_cancel_left, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun u _ ↦ by simp only [f]; ring
  have hf_bounds : ∀ r a j, 0 ≤ f r a j ∧ f r a j ≤ 1 := fun r a j ↦
    ⟨by dsimp [f]; positivity, by
      dsimp [f]; rw [inv_mul_eq_div, div_le_one hmpos]
      exact_mod_cast (Finset.card_filter_le Finset.univ _).trans_eq (Finset.card_fin m)⟩
  let S : ℝ := ∑ p : Fin n' × (Fin L → Fin q) × Fin L,
    |f 0 (p.2.1 p.2.2) p.1 - f p.2.2 (p.2.1 p.2.2) p.1|
  have hΔ_le_S : Δ ≤ (n' : ℝ)⁻¹ * S := calc
    Δ ≤ LHS - RHS := by linarith [hG₀_bd.2]
    _ ≤ |LHS - RHS| := le_abs_self _
    _ = (n' : ℝ)⁻¹ * |∑ j : Fin n', ∑ u : Fin L → Fin q,
          (∏ r : Fin L, f 0 (u r) j - ∏ r : Fin L, f r (u r) j) * maxOmegaLR ℓ ω₀ u| := by
        rw [hdiff_eq, abs_mul, abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n'))]
    _ ≤ (n' : ℝ)⁻¹ * ∑ j : Fin n', ∑ u : Fin L → Fin q,
          (∑ r : Fin L, |f 0 (u r) j - f r (u r) j|) := by
        refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
          (Finset.sum_le_sum fun j _ ↦ (Finset.abs_sum_le_sum_abs _ _).trans
            (Finset.sum_le_sum fun u _ ↦ ?_))) (inv_nonneg.mpr (Nat.cast_nonneg n'))
        rw [abs_mul]
        have hmb := maxOmegaLR_bounds hℓq.le hω₀ u
        exact (mul_le_mul (abs_prod_sub_prod_le Finset.univ (fun r ↦ f 0 (u r) j)
          (fun r ↦ f r (u r) j) (fun r _ ↦ hf_bounds 0 (u r) j) (fun r _ ↦ hf_bounds r (u r) j))
          (abs_le.mpr ⟨by linarith [hmb.1], hmb.2⟩)
          (abs_nonneg _) (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)).trans_eq (mul_one _)
    _ = (n' : ℝ)⁻¹ * S := by congr 1; simp only [S, Fintype.sum_prod_type]
  have hCS : S ^ 2 ≤ ((n' : ℝ) * ((q : ℝ) ^ L * (L : ℝ))) *
      ∑ p : Fin n' × (Fin L → Fin q) × Fin L,
        (f 0 (p.2.1 p.2.2) p.1 - f p.2.2 (p.2.1 p.2.2) p.1) ^ 2 := by
    simpa [S, sq_abs, Finset.card_univ, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin,
      mul_assoc] using sq_sum_le_card_mul_sum_sq (s := Finset.univ)
      (f := fun p : Fin n' × (Fin L → Fin q) × Fin L ↦
        |f 0 (p.2.1 p.2.2) p.1 - f p.2.2 (p.2.1 p.2.2) p.1|)
  have hsum_bd : ∑ p : Fin n' × (Fin L → Fin q) × Fin L,
      (f 0 (p.2.1 p.2.2) p.1 - f p.2.2 (p.2.1 p.2.2) p.1) ^ 2 ≤
      (n' : ℝ) * ((q : ℝ) ^ L * (L : ℝ)) * (2 / (m : ℝ) + 4 * (q : ℝ) ^ L * ε₁) := by
    rw [show (∑ p : Fin n' × (Fin L → Fin q) × Fin L,
          (f 0 (p.2.1 p.2.2) p.1 - f p.2.2 (p.2.1 p.2.2) p.1) ^ 2) =
        ∑ u : Fin L → Fin q, ∑ r : Fin L, ∑ j : Fin n', (f 0 (u r) j - f r (u r) j) ^ 2 by
      simp only [Fintype.sum_prod_type]; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun u _ ↦ Finset.sum_comm]
    exact (Finset.sum_le_sum fun u _ ↦ Finset.sum_le_sum fun r _ ↦ hvar_le r (u r)).trans_eq
      (by simp [Finset.sum_const, nsmul_eq_mul, mul_assoc]; ring)
  have hΔ_sq : Δ ^ 2 ≤ ((q : ℝ) ^ L * (L : ℝ)) ^ 2 * (2 / (m : ℝ) + 4 * (q : ℝ) ^ L * ε₁) := by
    have hCS' := mul_le_mul_of_nonneg_left hCS (by positivity : (0 : ℝ) ≤ (n' : ℝ)⁻¹ ^ 2)
    rw [← mul_assoc] at hCS'
    have hpow2 : Δ ^ 2 ≤ (n' : ℝ)⁻¹ ^ 2 * S ^ 2 :=
      (pow_le_pow_left₀ hΔ_pos.le hΔ_le_S 2).trans_eq (mul_pow _ _ 2)
    exact (hpow2.trans (hCS'.trans (mul_le_mul_of_nonneg_left hsum_bd (by positivity)))).trans_eq
      (by field_simp [hn'pos.ne'])
  exact not_lt_of_ge hΔ_sq hgap

/-- **Ramsey bound on low-`ℓ`-radius subcodes**: if every injective `L`-tuple in `C₂` achieves
`pStarLR q ℓ L ≤ avgRadLR ω (phiLRVec ℓ ∘ t)` for some `ω ∈ Ω`, then any subcode `B ⊆ C₂` with
`radCodeLR B ℓ ≤ 1 - ℓ / q - δ₁` has size strictly less than a constant `N_R` independent of
`n'` and `ε`. -/
theorem exists_ramsey_radCodeLR_bound {q ℓ L : ℕ} (hℓ : 1 ≤ ℓ) (hℓq : ℓ < q) (hL : ℓ < L)
    (Ω : Finset (Fin L → ℝ)) (hΩ : ∀ ω ∈ Ω, ω ∈ Optimization.piStdSimplex (Fin L))
    (hΩ_ne : Ω.Nonempty) {δ₁ : ℝ} (hδ₁_pos : 0 < δ₁) (hδ₁_le : δ₁ ≤ 1 - (ℓ : ℝ) / (q : ℝ)) :
    ∃ N_R : ℕ, ∀ (n' : ℕ) (C₂ : Finset (Fin n' → Fin q)),
      (∀ t : Fin L → Fin n' → Fin q, Function.Injective t → (∀ i, t i ∈ C₂) →
        ∃ ω ∈ Ω, pStarLR q ℓ L ≤ avgRadLR ω (phiLRVec ℓ ∘ t)) →
      ∀ B ⊆ C₂, radCodeLR B ℓ ≤ 1 - (ℓ : ℝ) / (q : ℝ) - δ₁ → B.card < N_R := by
  classical
  have hL2 : 2 ≤ L := by omega
  let p : ℝ := (ℓ : ℝ) / (q : ℝ) + δ₁ / 2
  let Δ : ℝ := (δ₁ / 2) * (pStarLR q ℓ L - fLR ℓ (Pqlp q ℓ p) (uniformDist L))
  have hΔ_pos : 0 < Δ := mul_pos (by positivity)
    (sub_pos.mpr (fLR_Pqlp_lt_pStarLR hℓ hℓq hL (p := p)
      (by dsimp [p]; linarith) (by dsimp [p]; linarith)))
  have hΔ2_pos : 0 < Δ ^ 2 := sq_pos_of_pos hΔ_pos
  let K : ℝ := ((q : ℝ) ^ L * (L : ℝ)) ^ 2
  let m : ℕ := Nat.ceil (4 * K / Δ ^ 2) + 1
  let M_grid : ℕ := Nat.ceil (8 * K * (q : ℝ) ^ L / Δ ^ 2) + 1
  have hm_ge : 1 ≤ m := Nat.le_add_left 1 _; have hM_ge : 1 ≤ M_grid := Nat.le_add_left 1 _
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm_ge
  have hM_pos : (0 : ℝ) < M_grid := Nat.cast_pos.mpr hM_ge
  have hgap : K * (2 / (m : ℝ) + 4 * (q : ℝ) ^ L * (M_grid : ℝ)⁻¹) < Δ ^ 2 := by
    have hm_lt : 4 * K < (m : ℝ) * Δ ^ 2 := (div_lt_iff₀ hΔ2_pos).mp
      (by simp only [m, Nat.cast_add, Nat.cast_one]; linarith [Nat.le_ceil (4 * K / Δ ^ 2)])
    have hM_lt : 8 * K * (q : ℝ) ^ L < (M_grid : ℝ) * Δ ^ 2 := (div_lt_iff₀ hΔ2_pos).mp
      (by simp only [M_grid, Nat.cast_add, Nat.cast_one]
          linarith [Nat.le_ceil (8 * K * (q : ℝ) ^ L / Δ ^ 2)])
    have h1 : K * (2 / (m : ℝ)) < Δ ^ 2 / 2 := by rw [← mul_div_assoc, div_lt_iff₀ hm_pos]; linarith
    have h2 : K * (4 * (q : ℝ) ^ L * (M_grid : ℝ)⁻¹) < Δ ^ 2 / 2 := by
      rw [← mul_assoc, inv_eq_one_div, ← mul_div_assoc, div_lt_iff₀ hM_pos]; linarith
    linarith
  let s_R : ℕ := L * m + L; let κ := ↥Ω × ((Fin L → Fin q) → Fin (M_grid + 1))
  have : Nonempty κ := ⟨(⟨hΩ_ne.choose, hΩ_ne.choose_spec⟩, fun _ ↦ 0)⟩
  obtain ⟨N_R, hRamsey⟩ := Finset.exists_isHypergraphRamsey L (fun _ : κ ↦ s_R)
  have hs_le_NR : s_R ≤ N_R := (Finset.exists_le_of_isHypergraphRamsey hRamsey).choose_spec
  refine ⟨N_R, fun n' C₂ hC₂ B hBC₂ hrad_B ↦ ?_⟩; by_contra! hNR
  have hn' : 0 < n' := by
    by_contra! hn0; have hn_eq : n' = 0 := Nat.le_zero.mp hn0; subst hn_eq
    have hle1 : B.card ≤ 1 := (Finset.card_le_univ B).trans (by simp)
    have h4 : 4 ≤ s_R := by dsimp [s_R]; nlinarith
    omega
  let embed : Fin N_R ↪ Fin n' → Fin q :=
    (Fin.castLEEmb hNR).trans (B.equivFin.symm.toEmbedding.trans (Function.Embedding.subtype _))
  have hembed_mem : ∀ x : Fin N_R, embed x ∈ B := fun x ↦ (B.equivFin.symm (Fin.castLE hNR x)).2
  let t_edge : {e : Finset (Fin N_R) // e.card = L} → Fin L → Fin n' → Fin q :=
    fun e r ↦ embed ((e.1.orderIsoOfFin e.2) r).1
  have hω_ex : ∀ e : {e : Finset (Fin N_R) // e.card = L},
      ∃ ω ∈ Ω, pStarLR q ℓ L ≤ avgRadLR ω (phiLRVec ℓ ∘ t_edge e) := fun e ↦
    hC₂ (t_edge e) (fun r₁ r₂ h12 ↦ (e.1.orderIsoOfFin e.2).injective
      (Subtype.ext (embed.injective h12))) fun r ↦ hBC₂ (hembed_mem ((e.1.orderIsoOfFin e.2) r).1)
  let col : {e : Finset (Fin N_R) // e.card = L} → κ := fun e ↦
    (⟨(hω_ex e).choose, (hω_ex e).choose_spec.1⟩,
      fun u ↦ ⟨min M_grid ⌊(M_grid : ℝ) * tupleType (t_edge e) u⌋₊,
        Nat.lt_succ_of_le (Nat.min_le_left _ _)⟩)
  obtain ⟨col₀, S₀, hS₀_card, hS₀_mono⟩ := Finset.isHypergraphRamsey_iff.mp hRamsey col
  let ω₀ : Fin L → ℝ := col₀.1.1
  let ν₀ : (Fin L → Fin q) → ℝ := fun u ↦ ((col₀.2 u).1 : ℝ) / M_grid
  let isoS := S₀.orderIsoOfFin hS₀_card
  let v : Fin s_R → Fin n' → Fin q := fun i ↦ embed (isoS i).1
  have hmono_eval : ∀ (idx : Fin L → Fin s_R) (hidx : StrictMono idx),
      ∃ (e : Finset (Fin N_R)) (he : e.card = L), e ⊆ S₀ ∧ t_edge ⟨e, he⟩ = v ∘ idx := by
    intro idx hidx; let f_emb : Fin L → Fin N_R := fun r ↦ (isoS (idx r)).1
    have hf_strict : StrictMono f_emb := fun r₁ r₂ hr12 ↦ isoS.lt_iff_lt.mpr (hidx hr12)
    let e : Finset (Fin N_R) := Finset.univ.image f_emb
    have he_card : e.card = L := by
      rw [Finset.card_image_of_injective _ hf_strict.injective, Finset.card_univ, Fintype.card_fin]
    have huniq := Finset.orderEmbOfFin_unique he_card
      (fun r ↦ Finset.mem_image_of_mem _ (Finset.mem_univ r)) hf_strict
    refine ⟨e, he_card, fun x hx ↦ let ⟨r, _, hr⟩ := Finset.mem_image.mp hx; hr ▸ (isoS (idx r)).2,
      funext fun r ↦ ?_⟩
    change embed ((e.orderIsoOfFin he_card) r).1 = v (idx r)
    rw [Finset.coe_orderIsoOfFin_apply, ← huniq]
  have hmono_rad : ∀ idx : Fin L → Fin s_R, StrictMono idx →
      pStarLR q ℓ L ≤ avgRadLR ω₀ (phiLRVec ℓ ∘ (v ∘ idx)) := fun idx hidx ↦ by
    obtain ⟨e, he, he_sub, hteq⟩ := hmono_eval idx hidx
    have hω_eq : (hω_ex ⟨e, he⟩).choose = ω₀ :=
      congrArg (fun c ↦ c.1.1) ((Finset.isUniformMono_iff.mp hS₀_mono) e he he_sub)
    exact hteq ▸ hω_eq ▸ (hω_ex ⟨e, he⟩).choose_spec.2
  have hmono_typ : ∀ idx : Fin L → Fin s_R, StrictMono idx → ∀ u : Fin L → Fin q,
      ν₀ u ≤ tupleType (v ∘ idx) u ∧ tupleType (v ∘ idx) u ≤ ν₀ u + (M_grid : ℝ)⁻¹ :=
    fun idx hidx u ↦ by
      obtain ⟨e, he, he_sub, hteq⟩ := hmono_eval idx hidx
      have hq_eq : min M_grid ⌊(M_grid : ℝ) * tupleType (t_edge ⟨e, he⟩) u⌋₊ = (col₀.2 u).1 :=
        congrArg Fin.val (congrFun (congrArg Prod.snd
          ((Finset.isUniformMono_iff.mp hS₀_mono) e he he_sub)) u)
      have htb := tupleType_bounds hn' (t_edge ⟨e, he⟩) u
      have hbound := quant_diff_le_inv hM_ge htb.1 htb.2
      dsimp only at hbound; rw [hq_eq, hteq] at hbound; exact hbound
  exact ramsey_block_variance_contradiction_lr hℓ hℓq hL hn' hm_ge hM_ge (hΩ ω₀ col₀.1.2) hδ₁_pos
    hδ₁_le hrad_B v (fun i₁ i₂ h12 ↦ isoS.injective (Subtype.ext (embed.injective h12)))
    (fun i ↦ hembed_mem (isoS i).1) ν₀ (fun u ↦ by dsimp [ν₀]; positivity)
    hmono_rad hmono_typ hgap

end RamseyBlockVariance

/-! ### 4. Uniform-Weight Average `ℓ`-Radius Bound (`avg_avgRadLR_uniformDist_le_pStarLR`) -/

section UniformWeightBound

/-- For any nonempty code `C ⊆ [q]^n`, the expected `avgRadLR (uniformDist L)` over uniform
`L`-tuples in `C` is at most `pStarLR q ℓ L`. -/
theorem avg_avgRadLR_uniformDist_le_pStarLR {q n ℓ L : ℕ} (hℓ : 1 ≤ ℓ) (hℓq : ℓ < q)
    (hL : ℓ < L) (hn : 0 < n) (C : Finset (Fin n → Fin q)) (hC : C.Nonempty) :
    (C.card : ℝ)⁻¹ ^ L *
        ∑ c : Fin L → C, avgRadLR (uniformDist L) (phiLRVec ℓ ∘ (fun i ↦ (c i).1)) ≤
      pStarLR q ℓ L := by
  have hCpos : (0 : ℝ) < C.card := Nat.cast_pos.mpr hC.card_pos
  have hnpos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have : Nonempty ↥C := hC.to_subtype
  obtain ⟨A₀, hA₀⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset (Fin q)))
    (by simpa using hℓq.le)
  let _ : Nonempty (LSet q ℓ) := ⟨⟨A₀, hA₀.2⟩⟩
  let P : Fin n → Fin q → ℝ := fun j a ↦
    (C.card : ℝ)⁻¹ * ((C.filter fun w : Fin n → Fin q ↦ w j = a).card : ℝ)
  have hP_mem : ∀ j : Fin n, P j ∈ Optimization.piStdSimplex (Fin q) := fun j ↦ by
    rw [Optimization.mem_piStdSimplex_iff, ProbabilityTheory.isProbDist_iff]
    refine ⟨fun _ ↦ by positivity, ?_⟩
    have hsum : ∑ a : Fin q, ((C.filter fun w : Fin n → Fin q ↦ w j = a).card : ℝ) = C.card := by
      exact_mod_cast (Finset.card_eq_sum_card_fiberwise (f := fun w : Fin n → Fin q ↦ w j)
        (s := C) (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _)).symm
    dsimp only [P]; rw [← Finset.mul_sum, hsum, inv_mul_cancel₀ hCpos.ne']
  have havg_eq := expect_tuple_avgRadLR_eq hℓ hℓq.le hn
    (uniformDist_mem_stdSimplex (by omega : 0 < L)) (fun (_ : Fin L) (w : ↥C) ↦ w.1)
  have hcard_filt : ∀ (j : Fin n) (a : Fin q),
      (Finset.univ.filter fun w : ↥C ↦ w.1 j = a).card =
        (C.filter fun w : Fin n → Fin q ↦ w j = a).card := fun j a ↦
    Finset.card_bij (fun w _ ↦ w.1)
      (fun w hw ↦ Finset.mem_filter.mpr ⟨w.2, (Finset.mem_filter.mp hw).2⟩)
      (fun _ _ _ _ h ↦ Subtype.ext h) fun w hw ↦ ⟨⟨w, (Finset.mem_filter.mp hw).1⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hw).2⟩, rfl⟩
  have hsum_fLR : (C.card : ℝ)⁻¹ ^ L *
      ∑ c : Fin L → C, avgRadLR (uniformDist L) (phiLRVec ℓ ∘ (fun i ↦ (c i).1)) =
      (n : ℝ)⁻¹ * ∑ j : Fin n, fLR ℓ (P j) (uniformDist L) := by
    rw [Fintype.card_coe] at havg_eq; rw [havg_eq]
    refine congrArg ((n : ℝ)⁻¹ * ·) (Finset.sum_congr rfl fun j _ ↦ ?_)
    rw [fLR_def]; dsimp only [P]; simp_rw [hcard_filt]
  rw [hsum_fLR]
  have hpt : ∀ j : Fin n, fLR ℓ (P j) (uniformDist L) ≤ pStarLR q ℓ L := fun j ↦ by
    let pj : ℝ := Finset.univ.sup' Finset.univ_nonempty fun A : LSet q ℓ ↦ ∑ a ∈ A.1, P j a
    have hpj_mem := sup_lSet_sum_mem_Icc hℓ hℓq.le (hP_mem j)
    have hℓq_le : (ℓ : ℝ) / (q : ℝ) ≤ 1 :=
      (div_le_one (Nat.cast_pos.mpr (by omega))).mpr (by exact_mod_cast hℓq.le)
    calc fLR ℓ (P j) (uniformDist L)
        ≤ fLR ℓ (Pqlp q ℓ pj) (uniformDist L) :=
          fLR_le_fLR_Pqlp hℓ hℓq (by omega) (hP_mem j)
      _ ≤ fLR ℓ (Pqlp q ℓ ((ℓ : ℝ) / (q : ℝ))) (uniformDist L) :=
          fLR_Pqlp_antitoneOn hℓ hℓq (by omega) ⟨le_rfl, hℓq_le⟩ hpj_mem hpj_mem.1
      _ = pStarLR q ℓ L := by
          rw [Pqlp_div_eq_uniformDist hℓ hℓq, fLR_uniformDist_uniformDist]
  calc (n : ℝ)⁻¹ * ∑ j : Fin n, fLR ℓ (P j) (uniformDist L)
      ≤ (n : ℝ)⁻¹ * ∑ _j : Fin n, pStarLR q ℓ L :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ hpt j) (by positivity)
    _ = pStarLR q ℓ L := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        ← mul_assoc, inv_mul_cancel₀ hnpos.ne', one_mul]

end UniformWeightBound

/-! ### 5. Main `O_{q,ℓ,L}(1 / ε)` List-Recovery Bound -/

section MainTheorem

private lemma case2_card_bound_lr {q n' ℓ L : ℕ} (hℓ : 1 ≤ ℓ) (hℓq : ℓ < q) (hL : ℓ < L)
    (hn' : 0 < n') (C₂ : Finset (Fin n' → Fin q)) (hC₂_pos : 0 < C₂.card)
    {ε cConst : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) (hcConst_nn : 0 ≤ cConst)
    (T : Finset (Fin L → Fin n' → Fin q))
    (hT_mem : ∀ t ∈ T, Function.Injective t ∧ ∀ i : Fin L, t i ∈ C₂)
    (hT_card : (C₂.card : ℝ) ^ L - cConst * (C₂.card : ℝ) ^ (L - 1) ≤ (T.card : ℝ))
    (hT_rad : ∀ t ∈ T, pStarLR q ℓ L + ε ≤ avgRadLR (uniformDist L) (phiLRVec ℓ ∘ t)) :
    (C₂.card : ℝ) ≤ cConst * (pStarLR q ℓ L + 1) / ε := by
  classical
  have hU_L : uniformDist L ∈ Optimization.piStdSimplex (Fin L) :=
    uniformDist_mem_stdSimplex (by omega)
  let T_sub : Finset (Fin L → ↥C₂) := Finset.univ.filter fun c ↦ (fun i ↦ (c i).1) ∈ T
  have hT_sub_card : T_sub.card = T.card := Finset.card_bij (fun c _ i ↦ (c i).1)
    (fun _ hc ↦ (Finset.mem_filter.mp hc).2)
    (fun _ _ _ _ h ↦ funext fun i ↦ Subtype.ext (congrFun h i))
    fun t ht ↦ ⟨fun i ↦ ⟨t i, (hT_mem t ht).2 i⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht⟩, rfl⟩
  have hsum_low : (T.card : ℝ) * (pStarLR q ℓ L + ε) ≤
      ∑ c : Fin L → ↥C₂, avgRadLR (uniformDist L) (phiLRVec ℓ ∘ (fun i ↦ (c i).1)) :=
    ((by rw [Finset.sum_const, hT_sub_card, nsmul_eq_mul] :
      (T.card : ℝ) * (pStarLR q ℓ L + ε) = ∑ _c ∈ T_sub, (pStarLR q ℓ L + ε)).trans_le
      (Finset.sum_le_sum fun c hc ↦ hT_rad _ (Finset.mem_filter.mp hc).2)).trans
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        fun c _ _ ↦ avgRadLR_nonneg hℓ hℓq.le hU_L _)
  have hcomb : (C₂.card : ℝ)⁻¹ ^ L * ((T.card : ℝ) * (pStarLR q ℓ L + ε)) ≤ pStarLR q ℓ L :=
    (mul_le_mul_of_nonneg_left hsum_low (by positivity)).trans
      (avg_avgRadLR_uniformDist_le_pStarLR hℓ hℓq hL hn' C₂ (Finset.card_pos.mp hC₂_pos))
  have hC₂_rpos : (0 : ℝ) < C₂.card := Nat.cast_pos.mpr hC₂_pos
  have hC₂_pow : ((C₂.card : ℝ) ^ L - cConst * (C₂.card : ℝ) ^ (L - 1)) * (pStarLR q ℓ L + ε) ≤
      (C₂.card : ℝ) ^ L * pStarLR q ℓ L := by
    have hmul := mul_le_mul_of_nonneg_left hcomb (by positivity : (0 : ℝ) ≤ (C₂.card : ℝ) ^ L)
    rw [← mul_assoc, inv_pow, mul_inv_cancel₀ (pow_ne_zero L hC₂_rpos.ne'), one_mul] at hmul
    exact (mul_le_mul_of_nonneg_right hT_card (by linarith [pStarLR_pos hℓ hℓq hL])).trans hmul
  have hpow_split : (C₂.card : ℝ) ^ L = (C₂.card : ℝ) ^ (L - 1) * (C₂.card : ℝ) := by
    rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ L)]
  have hle0 := nonpos_of_mul_nonpos_right
    (by rw [hpow_split] at hC₂_pow; linarith :
      (C₂.card : ℝ) ^ (L - 1) * ((C₂.card : ℝ) * ε - cConst * (pStarLR q ℓ L + ε)) ≤ 0)
    (pow_pos hC₂_rpos (L - 1))
  rw [le_div_iff₀ hε]
  exact (by linarith : (C₂.card : ℝ) * ε ≤ cConst * (pStarLR q ℓ L + ε)).trans
    (mul_le_mul_of_nonneg_left (by linarith) hcConst_nn)

/-- **Zero-rate `O_{q,ℓ,L}(1 / ε)` list-recovery size bound** (`list-rec-end.tex`; `intro.tex`):
for `q ≥ 3`, `1 ≤ ℓ < q`, and `ℓ < L`, there exists `C₀ > 0` (depending only on `q`, `ℓ`, and `L`)
such that every `(pStarLR q ℓ L + ε, ℓ, L)`-list-recoverable code `C ⊆ [q]^n` with `0 < ε ≤ 1`
satisfies `|C| ≤ C₀ / ε`. -/
theorem list_recoverable_card_bound (q ℓ L : ℕ) (hq : 3 ≤ q) (hℓ : 1 ≤ ℓ) (hℓq : ℓ < q)
    (hL : ℓ < L) :
    ∃ C₀ : ℝ, 0 < C₀ ∧
      ∀ (n : ℕ) (C : Finset (Fin n → Fin q)) (ε : ℝ),
        0 < ε → ε ≤ 1 →
        IsListRecoverable C (pStarLR q ℓ L + ε) ℓ L → (C.card : ℝ) ≤ C₀ / ε := by
  classical
  have hL2 : 2 ≤ L := by omega
  let τL : ℝ := pStarLR q ℓ L; have hτL_pos : 0 < τL := pStarLR_pos hℓ hℓq hL
  let r : ℕ := Nat.ceil (1 / τL)
  have hr_mul : 1 ≤ (r : ℝ) * τL := (div_le_iff₀ hτL_pos).mp (Nat.le_ceil _)
  obtain ⟨Ω, hΩ_simp, hΩ_att⟩ := exists_finset_omega_radLRRelaxed q ℓ L hℓ hℓq.le (by omega : 0 < L)
  have hΩ_ne : Ω.Nonempty := let ⟨ω, hω, _⟩ := hΩ_att 0 (fun _ ↦ Fin.elim0); ⟨ω, hω⟩
  let U_L : Fin L → ℝ := uniformDist L
  have hU_q : uniformDist q ∈ Optimization.piStdSimplex (Fin q) :=
    uniformDist_mem_stdSimplex (by omega)
  have hU_q_pos : ∀ x : Fin q, 0 < uniformDist q x := fun x ↦ by rw [uniformDist_apply]; positivity
  let Ω' : Finset (Fin L → ℝ) := Ω.erase U_L
  let ε₀ : ℝ := if hΩ' : Ω'.Nonempty then
    (q : ℝ)⁻¹ ^ L * Ω'.inf' hΩ' (fun ω ↦ τL - fLR ℓ (uniformDist q) ω) else 1
  have hε₀_pos : 0 < ε₀ := by
    dsimp only [ε₀]; split_ifs with hΩ'
    · refine mul_pos (by positivity) ((Finset.lt_inf'_iff hΩ').mpr fun ω hω ↦ sub_pos.mpr ?_)
      have hω_mem := (Finset.mem_erase.mp hω).2
      have hne : fLR ℓ (uniformDist q) ω ≠ fLR ℓ (uniformDist q) U_L := fun heq ↦
        (Finset.mem_erase.mp hω).1
          ((fLR_eq_fLR_uniformDist_iff hq hℓ hℓq hL hU_q hU_q_pos (hΩ_simp ω hω_mem)).mp heq)
      rw [show τL = fLR ℓ (uniformDist q) U_L from fLR_uniformDist_uniformDist.symm]
      exact lt_of_le_of_ne (fLR_le_fLR_uniformDist hU_q (hΩ_simp ω hω_mem)) hne
    · norm_num
  have hΩ'_gap : ∀ ω ∈ Ω, ω ≠ U_L → fLR ℓ (uniformDist q) ω + (q : ℝ) ^ L * ε₀ ≤ τL := by
    intro ω hω hne
    have hmem : ω ∈ Ω' := Finset.mem_erase.mpr ⟨hne, hω⟩; have hΩ' : Ω'.Nonempty := ⟨ω, hmem⟩
    have hqpos : (0 : ℝ) < q := Nat.cast_pos.mpr (by omega)
    have hε₀_eq : (q : ℝ) ^ L * ε₀ = Ω'.inf' hΩ' (fun ω ↦ τL - fLR ℓ (uniformDist q) ω) := by
      simp only [ε₀, hΩ', ↓reduceDIte, ← mul_assoc, inv_pow,
        mul_inv_cancel₀ (pow_ne_zero L hqpos.ne'), one_mul]
    linarith [Finset.inf'_le (fun ω ↦ τL - fLR ℓ (uniformDist q) ω) hmem]
  obtain ⟨δ₀, hδ₀_pos, hDich⟩ :=
    exists_randomLike_or_biased_subcode_lr q ℓ L hℓ hℓq (by omega : 1 ≤ L) hε₀_pos
  let δ₁ : ℝ := min δ₀ ((1 - (ℓ : ℝ) / (q : ℝ)) / 2)
  have hℓq_lt : (ℓ : ℝ) / (q : ℝ) < 1 := by
    rw [div_lt_one (Nat.cast_pos.mpr (by omega))]; exact_mod_cast hℓq
  have hδ₁_pos : 0 < δ₁ := lt_min hδ₀_pos (by linarith)
  obtain ⟨N_R, hRamsey_bound⟩ := exists_ramsey_radCodeLR_bound hℓ hℓq hL Ω hΩ_simp hΩ_ne
    hδ₁_pos ((min_le_right _ _).trans (by linarith))
  obtain ⟨M₀, cConst, hcConst_nn, hDich_NR⟩ := hDich N_R
  let B₀ : ℝ := max (max (L : ℝ) ((q : ℝ) ^ (r * L)))
    (max ((q : ℝ) ^ (r * L) * (M₀ : ℝ)) ((q : ℝ) ^ (r * L) * cConst * (τL + 1)))
  let C₀ : ℝ := B₀ + 1
  have hC₀_pos : 0 < C₀ := by
    have : (2 : ℝ) ≤ L := Nat.cast_le.mpr hL2
    have : (L : ℝ) ≤ B₀ := (le_max_left _ _).trans (le_max_left _ _)
    linarith
  refine ⟨C₀, hC₀_pos, fun n C ε hε hε1 hLR ↦ ?_⟩
  have hdiv_ge : ∀ x : ℝ, x ≤ B₀ → x ≤ C₀ / ε := fun x hx ↦ (le_div_iff₀ hε).mpr
    ((mul_le_mul_of_nonneg_right (hx.trans (le_add_of_nonneg_right zero_le_one)) hε.le).trans
      ((mul_le_mul_of_nonneg_left hε1 hC₀_pos.le).trans_eq (mul_one _)))
  by_cases hCL : C.card < L
  · exact hdiv_ge (C.card : ℝ) ((Nat.cast_le.mpr hCL.le).trans
      ((le_max_left _ _).trans (le_max_left _ _)))
  · by_cases hn : n ≤ r * L
    · have hcard_le : C.card ≤ q ^ (r * L) :=
        (by simpa using Finset.card_le_univ C : C.card ≤ Fintype.card (Fin n → Fin q)).trans
          ((Fintype.card_fun.trans (by simp)).le.trans (Nat.pow_le_pow_right (by omega) hn))
      exact hdiv_ge (C.card : ℝ) ((by exact_mod_cast hcard_le : (C.card : ℝ) ≤
        (q : ℝ) ^ (r * L)).trans ((le_max_right _ _).trans (le_max_left _ _)))
    · have hn_gt : r * L < n := Nat.lt_of_not_ge hn
      let n' := n - r * L; have hn' : 0 < n' := by omega
      obtain ⟨C₂, hC₂_card, hC₂_rad⟩ :=
        exists_suffix_subcode_radLRRelaxed hℓ hℓq hL hn_gt hε hr_mul hLR
      by_cases hC₂_small : C₂.card < M₀
      · exact hdiv_ge (C.card : ℝ) ((hC₂_card.trans (mul_le_mul_of_nonneg_left
          (Nat.cast_le.mpr hC₂_small.le) (by positivity))).trans
            ((le_max_left _ _).trans (le_max_right _ _)))
      · by_cases hC₂0 : C₂.card = 0
        · exact (by simpa [hC₂0] using hC₂_card : (C.card : ℝ) ≤ 0).trans
            (div_nonneg hC₀_pos.le hε.le)
        · have hno_bias : ¬ ∃ B ⊆ C₂, N_R ≤ B.card ∧
              radCodeLR B ℓ ≤ 1 - (ℓ : ℝ) / (q : ℝ) - δ₀ := by
            rintro ⟨B, hBC₂, hBNR, hBrad⟩
            have hC₂_avg : ∀ t : Fin L → Fin n' → Fin q,
                Function.Injective t → (∀ i, t i ∈ C₂) →
                ∃ ω ∈ Ω, τL ≤ avgRadLR ω (phiLRVec ℓ ∘ t) := fun t ht_inj ht_mem ↦
              let ⟨ω, hω_mem, hω_eq⟩ := hΩ_att n' t
              ⟨ω, hω_mem, by linarith [hC₂_rad t ht_inj ht_mem, hω_eq]⟩
            exact not_lt_of_ge hBNR (hRamsey_bound n' C₂ hC₂_avg B hBC₂ (by
              have hδ₁_le_δ₀ : δ₁ ≤ δ₀ := min_le_left _ _
              linarith))
          rcases hDich_NR n' C₂ (Nat.le_of_not_lt hC₂_small) with
            hcase1 | ⟨T, hT_mem, hT_card, hT_prop⟩
          · exact (hno_bias hcase1).elim
          · have hT_rad : ∀ t ∈ T, τL + ε ≤ avgRadLR U_L (phiLRVec ℓ ∘ t) := fun t ht ↦ by
              have hrad_t := hC₂_rad t (hT_mem t ht).1 (hT_mem t ht).2
              obtain ⟨ω, hω_mem, hω_eq⟩ := hΩ_att n' t
              have hω_U : ω = U_L := by
                by_contra hne
                have hgap_ω := hΩ'_gap ω hω_mem hne
                have hclose := (abs_sub_le_iff.mp ((hT_prop t ht).2 ω (hΩ_simp ω hω_mem))).1
                linarith
              rwa [← hω_U, hω_eq]
            have hC₂_le := case2_card_bound_lr hℓ hℓq hL hn' C₂ (Nat.pos_of_ne_zero hC₂0) hε hε1
              hcConst_nn T hT_mem hT_card hT_rad
            have hC_le : (C.card : ℝ) ≤ ((q : ℝ) ^ (r * L) * cConst * (τL + 1)) / ε :=
              hC₂_card.trans ((mul_le_mul_of_nonneg_left hC₂_le (by positivity)).trans_eq (by ring))
            exact hC_le.trans (div_le_div_of_nonneg_right ((le_max_right _ _).trans
              ((le_max_right _ _).trans (le_add_of_nonneg_right zero_le_one))) hε.le)

end MainTheorem

end Papers.arxiv_2309_01800
