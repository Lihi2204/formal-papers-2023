module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Ali Azimi, R. B. Bapat, and Mohammad Farrokhi
Derakhshandeh Ghouchan, "Moore-Penrose inverses of incidence matrices", arXiv:2305.12929 (v1),
https://arxiv.org/abs/2305.12929v1. Original paper copyright (c) 2023 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md. -/

public import PaperLib.Combinatorics.SetFamily.GrassmannSpace

import PaperLib.LinearAlgebra.Projectivization.FlagKneser

/-!
# Subspace Slice Intersection Counting Formulas

This module formalizes the preliminary Grassmannian subspace intersection counting lemmas of
Section 3 ("Vector space inclusion incidence matrices", lines 140–159) of A. Azimi, R. B. Bapat,
and M. Farrokhi D. G., *Moore-Penrose inverses of incidence matrices*, `arXiv:2305.12929v1`, in
standard Lean axioms.

Over any finite division ring `F` of cardinality `q = Fintype.card F` and finite-dimensional left
`F`-vector space `V` of dimension `n = Module.finrank F V`, we establish:

1. **Upward slice intersection counting (`Papers.arxiv_2305_12929.card_slice_superset_inf_eq_aux`,
   `Papers.arxiv_2305_12929.card_slice_superset_inf_eq`,
   `Papers.arxiv_2305_12929.card_slice_superset_inf_eq_of_le`)**: given `r`-dimensional
   subspaces `R, R'` of `V` with `k = dim_F (R ⊓ R')`, passing to the quotient `V ⧸ R` via
   `Submodule.quotPointEquiv` enumerates all `c`-dimensional subspaces `C ≥ R` whose intersection
   `C ⊓ R'` has dimension `i`:
   $$\binom{r - k}{i - k}_q \binom{n - (2r - k)}{c + k - (r + i)}_q q^{(c + k - (r + i))(r - i)}$$
   when `k ≤ i` and `r + i ≤ c + k`, and `0` otherwise. When `r ≤ c ≤ n - r`, the second upper
   index simplifies to `n - 2 * r + k`.
2. **Downward slice intersection counting (`Papers.arxiv_2305_12929.card_slice_subset_inf_eq`)**:
   given `c`-dimensional subspaces `C, C'` of `V` with `k = dim_F (C ⊓ C')` and `i ≤ r`,
   restricting to subspaces of `C'` enumerates all `r`-dimensional subspaces `R ≤ C'` whose
   intersection `R ⊓ C` has dimension `i`:
   $$\binom{k}{i}_q \binom{c - k}{r - i}_q q^{(r - i)(k - i)}.$$
3. **Concrete witnesses for both source statement discrepancies on `Fin 3 → ZMod 2`
   (`Papers.arxiv_2305_12929.counterexample_lemma31_printed_upper_index`,
   `Papers.arxiv_2305_12929.counterexample_lemma32_printed_superset`)**.

## Main declarations

- `Papers.arxiv_2305_12929.card_slice_superset_inf_eq_aux`: unconditional upward `Grassmann.Slice`
  intersection count valid for all `r c i : ℕ` without upper-bound assumptions on `r + c`.
- `Papers.arxiv_2305_12929.card_slice_superset_inf_eq`,
  `Papers.arxiv_2305_12929.card_slice_superset_inf_eq_of_le`: repaired upward `Grassmann.Slice`
  intersection count under `r ≤ c ≤ dim_F V - r` and `k ≤ i ≤ r`.
- `Papers.arxiv_2305_12929.counterexample_lemma31_printed_upper_index`: concrete witness on
  `Fin 3 → ZMod 2` (`q = 2, n = 3, k = 0, i = 0, r = 1, c = 2`) where the actual count is `2`
  while the printed upper index `n - 2k + r` evaluates to `30`.
- `Papers.arxiv_2305_12929.card_slice_subset_inf_eq`: repaired downward `Grassmann.Slice`
  intersection count for `r`-dimensional subspaces `R ≤ C'` meeting `C` in dimension `i`.
- `Papers.arxiv_2305_12929.counterexample_lemma32_printed_superset`: concrete witness on
  `Fin 3 → ZMod 2` (`q = 2, n = 3, i = 0, k = 1, r = 1, c = 2`) comparing the literal `C' ≤ R`
  count (`0`) with the repaired `R ≤ C'` count (`2`).

## Source correspondence

From `main.tex` (`arXiv:2305.12929v1`), Section 3 (lines 140–159):

- Lemma 3.1 (unlabelled `\begin{lemma}`, lines 140–148):
  `Papers.arxiv_2305_12929.card_slice_superset_inf_eq_aux`,
  `Papers.arxiv_2305_12929.card_slice_superset_inf_eq`,
  `Papers.arxiv_2305_12929.card_slice_superset_inf_eq_of_le`,
  `Papers.arxiv_2305_12929.counterexample_lemma31_printed_upper_index`.
- Lemma 3.2 (unlabelled `\begin{lemma}`, lines 150–158):
  `Papers.arxiv_2305_12929.card_slice_subset_inf_eq`,
  `Papers.arxiv_2305_12929.counterexample_lemma32_printed_superset`.

## Formalization Notes

Two typographical discrepancies in lines 140–158 of `arXiv:2305.12929v1` are repaired and
documented with concrete counterexamples over `ZMod 2`:

1. **Upper index in Lemma 3.1 (lines 142 and 146)**: the displayed formula writes
   $\binom{n - 2k + r}{c - r - i + k}_q$ instead of $\binom{n - 2r + k}{c - r - i + k}_q$. In the
   proof on line 145, passing to the quotient leaves ambient dimension $n - r - i + k$ and subspace
   dimension $r - i$, whose difference is $(n - r - i + k) - (r - i) = n - 2r + k$ (and Lemma
   3.5(i) on line 187 uses the repaired index $\binom{n - 2r + k}{c - r - i + k}_q$). Over
   `V = Fin 3 → ZMod 2` with `k = 0, i = 0, r = 1, c = 2`, the true count is `2` whereas the
   printed expression yields `30`
   (`Papers.arxiv_2305_12929.counterexample_lemma31_printed_upper_index`). In addition, because
   natural-number subtraction in Lean truncates `c + k - (r + i)` to `0` when `c + k < r + i`
   (where line 138 defines $\binom{n}{m}_q = 0$ for $m < 0$),
   `Papers.arxiv_2305_12929.card_slice_superset_inf_eq` guards the count with
   `if r + i ≤ c + k then ... else 0`.
2. **Inclusion direction in Lemma 3.2 (line 151)**: the statement asks for $r$-dimensional
   subspaces $R \supseteq C'$ with $0 \le i \le k \le r \le c$, whereas both its proof on line 155
   (which uses $R \cap C \subseteq C \cap C'$) and its application to $(M^* M)_{C, C'}$ in Lemma
   3.5(ii) (line 197) require $R \subseteq C'$. Over `V = Fin 3 → ZMod 2` with
   `i = 0, k = 1, r = 1, c = 2`, no $1$-dimensional subspace contains a $2$-dimensional subspace
   `C'`, so the literal $R \supseteq C'$ count is `0` while the printed formula and the repaired
   $R \subseteq C'$ count both equal `2`
   (`Papers.arxiv_2305_12929.counterexample_lemma32_printed_superset`).
-/

@[expose] public section

namespace Papers.arxiv_2305_12929

open Finset

/-! ### 1. Upward Subspace-Slice Intersection Counting -/

section UpwardCounting

private lemma map_mkQ_inf_eq {F V : Type*} [DivisionRing F] [AddCommGroup V] [Module F V]
    {P U W : Submodule F V} (hPU : P ≤ U) :
    (U.map P.mkQ) ⊓ (W.map P.mkQ) = (U ⊓ W).map P.mkQ := by
  refine le_antisymm ?_ (le_inf (Submodule.map_mono inf_le_left) (Submodule.map_mono inf_le_right))
  rintro y ⟨⟨u, hu, rfl⟩, ⟨w, hw, hw_eq⟩⟩
  have hdiff : u - w ∈ P := by
    rw [← Submodule.ker_mkQ P, LinearMap.mem_ker, map_sub, hw_eq, sub_self]
  have hwU : w ∈ U := sub_sub_cancel u w ▸ sub_mem hu (hPU hdiff)
  exact ⟨w, ⟨hwU, hw⟩, hw_eq⟩

private lemma finrank_map_mkQ_eq_sub_finrank_inf {F V : Type*} [DivisionRing F] [AddCommGroup V]
    [Module F V] [FiniteDimensional F V] (P W : Submodule F V) :
    Module.finrank F ↥(W.map P.mkQ) = Module.finrank F W - Module.finrank F ↥(P ⊓ W) := by
  have hmap : W.map P.mkQ = (P ⊔ W).map P.mkQ := by
    rw [Submodule.map_sup, Submodule.mkQ_map_self, bot_sup_eq]
  rw [hmap, Submodule.finrank_map_mkQ_eq le_sup_left]
  have hsup := Submodule.finrank_sup_add_finrank_inf_eq P W
  have hle : Module.finrank F ↥(P ⊓ W) ≤ Module.finrank F W := Submodule.finrank_mono inf_le_right
  omega

/-- Over a finite division ring `F` of cardinality `q = Fintype.card F` and finite-dimensional left
`F`-vector space `V`, for any `r`-dimensional subspaces `R, R'` of `V` with
`k = Module.finrank F ↥(R.1 ⊓ R'.1)` and any `c, i : ℕ`, the number of `c`-dimensional subspaces
`C ≥ R.1` satisfying `Module.finrank F ↥(C.1 ⊓ R'.1) = i` equals
`qBinom q (r - k) (i - k) * qBinom q (Module.finrank F V - (2 * r - k)) (c + k - (r + i)) *
q ^ ((c + k - (r + i)) * (r - i))` when `k ≤ i` and `r + i ≤ c + k`, and `0` otherwise. -/
theorem card_slice_superset_inf_eq_aux {F V : Type*} [DivisionRing F] [Fintype F]
    [AddCommGroup V] [Module F V] [FiniteDimensional F V] {r c : ℕ}
    (R R' : Grassmann.Slice F V r) (i : ℕ)
    [DecidablePred fun C : Grassmann.Slice F V c ↦
      R.1 ≤ C.1 ∧ Module.finrank F ↥(C.1 ⊓ R'.1) = i] :
    #(Finset.univ.filter fun C : Grassmann.Slice F V c ↦
        R.1 ≤ C.1 ∧ Module.finrank F ↥(C.1 ⊓ R'.1) = i) =
      let q := Fintype.card F
      let k := Module.finrank F ↥(R.1 ⊓ R'.1)
      if k ≤ i ∧ r + i ≤ c + k then
        qBinom q (r - k) (i - k) *
          qBinom q (Module.finrank F V - (2 * r - k)) (c + k - (r + i)) *
          q ^ ((c + k - (r + i)) * (r - i))
      else 0 := by
  classical
  rw [Finset.filter_congr_decidable]
  dsimp only
  set q := Fintype.card F
  set k := Module.finrank F ↥(R.1 ⊓ R'.1)
  have hk_le_r : k ≤ r := (Submodule.finrank_mono inf_le_left).trans_eq R.2
  split_ifs with hcond
  · rcases hcond with ⟨hki, hric⟩
    have : Finite V := Module.finite_of_finite F
    have : Finite (V ⧸ R.1) := Finite.of_surjective R.1.mkQ R.1.mkQ_surjective
    let _ : Fintype (V ⧸ R.1) := Fintype.ofFinite (V ⧸ R.1)
    let a : Submodule F (V ⧸ R.1) := R'.1.map R.1.mkQ
    have hbij :
        #(Finset.univ.filter fun C : Grassmann.Slice F V c ↦
            R.1 ≤ C.1 ∧ Module.finrank F ↥(C.1 ⊓ R'.1) = i) =
          #(Finset.univ.filter fun b : Submodule F (V ⧸ R.1) ↦
              Module.finrank F b = c - r ∧ Module.finrank F ↥(b ⊓ a) = i - k) := by
      refine Finset.card_bij'
        (fun C hC ↦ Submodule.quotPointEquiv R.1 ⟨C.1, (mem_filter.mp hC).2.1⟩)
        (fun b hb ↦
          ⟨((Submodule.quotPointEquiv R.1).symm b).1, by
            have hb1 := (mem_filter.mp hb).2.1
            have hU2 := ((Submodule.quotPointEquiv R.1).symm b).2
            have hmap : ((Submodule.quotPointEquiv R.1).symm b).1.map R.1.mkQ = b := by
              rw [← Submodule.quotPointEquiv_apply, OrderIso.apply_symm_apply]
            have hdimU := Submodule.finrank_map_mkQ_eq hU2
            rw [hmap, hb1, R.2] at hdimU
            have hrU : r ≤ Module.finrank F ((Submodule.quotPointEquiv R.1).symm b).1 :=
              R.2.symm.trans_le (Submodule.finrank_mono hU2)
            omega⟩)
        ?_ ?_ ?_ ?_
      · intro C hC
        rcases (mem_filter.mp hC).2 with ⟨hRC, hCi⟩
        simp only [mem_filter, mem_univ, true_and, Submodule.quotPointEquiv_apply]
        refine ⟨?_, ?_⟩
        · rw [Submodule.finrank_map_mkQ_eq hRC, C.2, R.2]
        · dsimp only [a]
          rw [map_mkQ_inf_eq hRC, finrank_map_mkQ_eq_sub_finrank_inf, hCi, ← inf_assoc,
            inf_eq_left.mpr hRC]
      · intro b hb
        rcases (mem_filter.mp hb).2 with ⟨_, hb2⟩
        have hU2 := ((Submodule.quotPointEquiv R.1).symm b).2
        have hmap : ((Submodule.quotPointEquiv R.1).symm b).1.map R.1.mkQ = b := by
          rw [← Submodule.quotPointEquiv_apply, OrderIso.apply_symm_apply]
        simp only [mem_filter, mem_univ, true_and]
        refine ⟨hU2, ?_⟩
        have hba : b ⊓ a = (((Submodule.quotPointEquiv R.1).symm b).1 ⊓ R'.1).map R.1.mkQ := by
          dsimp only [a]
          rw [← map_mkQ_inf_eq hU2, hmap]
        have hinf_dim :
            Module.finrank F ↥(b ⊓ a) =
              Module.finrank F ↥(((Submodule.quotPointEquiv R.1).symm b).1 ⊓ R'.1) - k := by
          rw [hba, finrank_map_mkQ_eq_sub_finrank_inf, ← inf_assoc, inf_eq_left.mpr hU2]
        have hk_le_U : k ≤ Module.finrank F ↥(((Submodule.quotPointEquiv R.1).symm b).1 ⊓ R'.1) :=
          Submodule.finrank_mono (inf_le_inf_right R'.1 hU2)
        omega
      · intro C hC
        apply Subtype.ext
        dsimp only
        rw [OrderIso.symm_apply_apply]
      · intro b _
        exact (Submodule.quotPointEquiv R.1).apply_symm_apply b
    have hhk : i - k ≤ c - r := by omega
    have hdim_a : Module.finrank F a = r - k := by
      dsimp only [a]
      rw [finrank_map_mkQ_eq_sub_finrank_inf, R'.2]
    have hdim_Q : Module.finrank F (V ⧸ R.1) = Module.finrank F V - r := by
      have hqdim := R.1.finrank_quotient_add_finrank
      rw [R.2] at hqdim
      omega
    rw [hbij, Submodule.card_finrank_eq_and_finrank_inf_eq a hhk, hdim_a, hdim_Q]
    have h1 : Module.finrank F V - r - (r - k) = Module.finrank F V - (2 * r - k) := by omega
    have h2 : c - r - (i - k) = c + k - (r + i) := by omega
    have h3 : (r - k - (i - k)) * (c - r - (i - k)) = (c + k - (r + i)) * (r - i) := by
      rw [show r - k - (i - k) = r - i by omega, h2, mul_comm]
    rw [h3, h1, h2]
  · rw [card_eq_zero, filter_eq_empty_iff]
    intro C _ ⟨hRC, hCi⟩
    apply hcond
    have hki : k ≤ i := hCi ▸ Submodule.finrank_mono (inf_le_inf_right R'.1 hRC)
    have hsup := Submodule.finrank_sup_add_finrank_inf_eq R.1 (C.1 ⊓ R'.1)
    have hinf : R.1 ⊓ (C.1 ⊓ R'.1) = R.1 ⊓ R'.1 := by
      rw [← inf_assoc, inf_eq_left.mpr hRC]
    rw [hinf, R.2, hCi] at hsup
    have hleC : Module.finrank F ↥(R.1 ⊔ (C.1 ⊓ R'.1)) ≤ c :=
      (Submodule.finrank_mono (sup_le hRC inf_le_left)).trans_eq C.2
    exact ⟨hki, by omega⟩

/-- Over a finite division ring `F` of cardinality `q = Fintype.card F` and finite-dimensional left
`F`-vector space `V`, for `r`-dimensional subspaces `R, R'` of `V` with
`k = Module.finrank F ↥(R.1 ⊓ R'.1)` satisfying `k ≤ i ≤ r ≤ c ≤ Module.finrank F V - r`, the
number of `c`-dimensional subspaces `C ≥ R.1` with `Module.finrank F ↥(C.1 ⊓ R'.1) = i` equals
`qBinom q (r - k) (i - k) * qBinom q (Module.finrank F V - 2 * r + k) (c + k - (r + i)) *
q ^ ((c + k - (r + i)) * (r - i))` when `r + i ≤ c + k`, and `0` otherwise. -/
theorem card_slice_superset_inf_eq {F V : Type*} [DivisionRing F] [Fintype F]
    [AddCommGroup V] [Module F V] [FiniteDimensional F V] {r c i : ℕ}
    (hrc : r ≤ c) (hcnr : c ≤ Module.finrank F V - r)
    (R R' : Grassmann.Slice F V r) (hki : Module.finrank F ↥(R.1 ⊓ R'.1) ≤ i) (hir : i ≤ r)
    [DecidablePred fun C : Grassmann.Slice F V c ↦
      R.1 ≤ C.1 ∧ Module.finrank F ↥(C.1 ⊓ R'.1) = i] :
    #(Finset.univ.filter fun C : Grassmann.Slice F V c ↦
        R.1 ≤ C.1 ∧ Module.finrank F ↥(C.1 ⊓ R'.1) = i) =
      let q := Fintype.card F
      let k := Module.finrank F ↥(R.1 ⊓ R'.1)
      if r + i ≤ c + k then
        qBinom q (r - k) (i - k) *
          qBinom q (Module.finrank F V - 2 * r + k) (c + k - (r + i)) *
          q ^ ((c + k - (r + i)) * (r - i))
      else 0 := by
  rw [card_slice_superset_inf_eq_aux R R' i]
  dsimp only
  have hk_le_r : Module.finrank F ↥(R.1 ⊓ R'.1) ≤ r := hki.trans hir
  have hr_le_n : r ≤ Module.finrank F V := R.2 ▸ Submodule.finrank_le R.1
  have hsub :
      Module.finrank F V - (2 * r - Module.finrank F ↥(R.1 ⊓ R'.1)) =
        Module.finrank F V - 2 * r + Module.finrank F ↥(R.1 ⊓ R'.1) := by omega
  by_cases hric : r + i ≤ c + Module.finrank F ↥(R.1 ⊓ R'.1) <;> simp [hki, hric, hsub]

/-- Specialization of `Papers.arxiv_2305_12929.card_slice_superset_inf_eq` when
`r + i ≤ c + Module.finrank F ↥(R.1 ⊓ R'.1)`. -/
theorem card_slice_superset_inf_eq_of_le {F V : Type*} [DivisionRing F] [Fintype F]
    [AddCommGroup V] [Module F V] [FiniteDimensional F V] {r c i : ℕ}
    (hrc : r ≤ c) (hcnr : c ≤ Module.finrank F V - r)
    (R R' : Grassmann.Slice F V r) (hki : Module.finrank F ↥(R.1 ⊓ R'.1) ≤ i) (hir : i ≤ r)
    (hric : r + i ≤ c + Module.finrank F ↥(R.1 ⊓ R'.1))
    [DecidablePred fun C : Grassmann.Slice F V c ↦
      R.1 ≤ C.1 ∧ Module.finrank F ↥(C.1 ⊓ R'.1) = i] :
    #(Finset.univ.filter fun C : Grassmann.Slice F V c ↦
        R.1 ≤ C.1 ∧ Module.finrank F ↥(C.1 ⊓ R'.1) = i) =
      let q := Fintype.card F
      let k := Module.finrank F ↥(R.1 ⊓ R'.1)
      qBinom q (r - k) (i - k) *
        qBinom q (Module.finrank F V - 2 * r + k) (c + k - (r + i)) *
        q ^ ((c + k - (r + i)) * (r - i)) := by
  rw [card_slice_superset_inf_eq hrc hcnr R R' hki hir]
  simp [hric]

end UpwardCounting

/-! ### 2. Downward Subspace-Slice Intersection Counting -/

section DownwardCounting

private lemma map_subtype_inf_eq {F V : Type*} [DivisionRing F] [AddCommGroup V] [Module F V]
    (W C : Submodule F V) (u : Submodule F W) :
    (u.map W.subtype) ⊓ C = (u ⊓ C.comap W.subtype).map W.subtype := by
  ext x
  simp only [Submodule.mem_inf, Submodule.mem_map, Submodule.mem_comap, Submodule.coe_subtype]
  exact ⟨fun ⟨⟨y, hyu, hyx⟩, hyC⟩ ↦ ⟨y, ⟨hyu, hyx.symm ▸ hyC⟩, hyx⟩,
    fun ⟨y, ⟨hyu, hyC⟩, hyx⟩ ↦ ⟨⟨y, hyu, hyx⟩, hyx ▸ hyC⟩⟩

/-- Over a finite division ring `F` of cardinality `q = Fintype.card F` and finite-dimensional left
`F`-vector space `V`, for `c`-dimensional subspaces `C, C'` of `V` with
`k = Module.finrank F ↥(C.1 ⊓ C'.1)` and `i ≤ r`, the number of `r`-dimensional subspaces
`R ≤ C'.1` satisfying `Module.finrank F ↥(R.1 ⊓ C.1) = i` equals
`qBinom q k i * qBinom q (c - k) (r - i) * q ^ ((r - i) * (k - i))`. -/
theorem card_slice_subset_inf_eq {F V : Type*} [DivisionRing F] [Fintype F]
    [AddCommGroup V] [Module F V] [FiniteDimensional F V] {r c i : ℕ}
    (hir : i ≤ r) (C C' : Grassmann.Slice F V c)
    [DecidablePred fun R : Grassmann.Slice F V r ↦
      R.1 ≤ C'.1 ∧ Module.finrank F ↥(R.1 ⊓ C.1) = i] :
    #(Finset.univ.filter fun R : Grassmann.Slice F V r ↦
        R.1 ≤ C'.1 ∧ Module.finrank F ↥(R.1 ⊓ C.1) = i) =
      let q := Fintype.card F
      let k := Module.finrank F ↥(C.1 ⊓ C'.1)
      qBinom q k i * qBinom q (c - k) (r - i) * q ^ ((r - i) * (k - i)) := by
  classical
  rw [Finset.filter_congr_decidable]
  dsimp only
  have : Finite V := Module.finite_of_finite F
  let _ : Fintype C'.1 := Fintype.ofFinite C'.1
  let a : Submodule F C'.1 := C.1.comap C'.1.subtype
  have hbij :
      #(Finset.univ.filter fun R : Grassmann.Slice F V r ↦
          R.1 ≤ C'.1 ∧ Module.finrank F ↥(R.1 ⊓ C.1) = i) =
        #(Finset.univ.filter fun u : Submodule F C'.1 ↦
            Module.finrank F u = r ∧ Module.finrank F ↥(u ⊓ a) = i) := by
    refine Finset.card_bij'
      (fun R _ ↦ R.1.comap C'.1.subtype)
      (fun u hu ↦
        ⟨u.map C'.1.subtype,
          (Submodule.equivMapOfInjective C'.1.subtype C'.1.injective_subtype
            u).symm.finrank_eq.trans (mem_filter.mp hu).2.1⟩)
      ?_ ?_ ?_ ?_
    · intro R hR
      rcases (mem_filter.mp hR).2 with ⟨hRC', hRi⟩
      simp only [mem_filter, mem_univ, true_and]
      refine ⟨(Submodule.comapSubtypeEquivOfLe hRC').finrank_eq.trans R.2, ?_⟩
      dsimp only [a]
      rw [← Submodule.comap_inf]
      exact (Submodule.comapSubtypeEquivOfLe (inf_le_left.trans hRC')).finrank_eq.trans hRi
    · intro u hu
      rcases (mem_filter.mp hu).2 with ⟨_, hu2⟩
      simp only [mem_filter, mem_univ, true_and]
      refine ⟨Submodule.map_subtype_le C'.1 u, ?_⟩
      rw [map_subtype_inf_eq]
      exact (Submodule.equivMapOfInjective C'.1.subtype C'.1.injective_subtype
        (u ⊓ a)).symm.finrank_eq.trans hu2
    · intro R hR
      apply Subtype.ext
      dsimp only
      rw [Submodule.map_comap_subtype, inf_eq_right.mpr (mem_filter.mp hR).2.1]
    · intro u _
      exact Submodule.comap_map_eq_of_injective C'.1.injective_subtype u
  have ha_eq : a = (C.1 ⊓ C'.1).comap C'.1.subtype := by
    ext x
    simp [a]
  have hdim_a : Module.finrank F a = Module.finrank F ↥(C.1 ⊓ C'.1) := by
    rw [ha_eq]
    exact (Submodule.comapSubtypeEquivOfLe (inf_le_right : C.1 ⊓ C'.1 ≤ C'.1)).finrank_eq
  rw [hbij, Submodule.card_finrank_eq_and_finrank_inf_eq a hir, hdim_a, C'.2,
    mul_comm (Module.finrank F ↥(C.1 ⊓ C'.1) - i) (r - i)]

end DownwardCounting

/-! ### 3. Concrete Counterexamples for the Printed Upper Index and Inclusion Direction -/

section Counterexamples

/-- Concrete witness on `V = Fin 3 → ZMod 2` (`q = 2, n = 3`) with `k = 0, i = 0, r = 1, c = 2`
(`0 ≤ k ≤ i ≤ r ≤ c ≤ n - r`) and coordinate lines `R = span {e₀}` and `R' = span {e₁}`: their
intersection has dimension `0`, the number of `2`-dimensional subspaces `C ≥ R` meeting `R'` in
dimension `0` equals `2`, whereas evaluating the upper index `n - 2k + r` instead of `n - 2r + k`
produces `30`. -/
theorem counterexample_lemma31_printed_upper_index :
    let R : Grassmann.Slice (ZMod 2) (Fin 3 → ZMod 2) 1 :=
      ⟨Submodule.span (ZMod 2) {Pi.single 0 1}, finrank_span_singleton (by simp)⟩
    let R' : Grassmann.Slice (ZMod 2) (Fin 3 → ZMod 2) 1 :=
      ⟨Submodule.span (ZMod 2) {Pi.single 1 1}, finrank_span_singleton (by simp)⟩
    Module.finrank (ZMod 2) (Fin 3 → ZMod 2) = 3 ∧
      Fintype.card (ZMod 2) = 2 ∧
      Module.finrank (ZMod 2) ↥(R.1 ⊓ R'.1) = 0 ∧
      (by classical exact #(Finset.univ.filter fun C : Grassmann.Slice (ZMod 2) (Fin 3 → ZMod 2) 2 ↦
          R.1 ≤ C.1 ∧ Module.finrank (ZMod 2) ↥(C.1 ⊓ R'.1) = 0)) = 2 ∧
      qBinom 2 (1 - 0) (0 - 0) * qBinom 2 (3 - 2 * 0 + 1) (2 - 1 - 0 + 0) *
          2 ^ ((2 - 1 - 0 + 0) * (1 - 0)) = 30 ∧
      (by classical exact #(Finset.univ.filter fun C : Grassmann.Slice (ZMod 2) (Fin 3 → ZMod 2) 2 ↦
          R.1 ≤ C.1 ∧ Module.finrank (ZMod 2) ↥(C.1 ⊓ R'.1) = 0)) ≠ 30 := by
  intro R R'
  classical
  have hdimV : Module.finrank (ZMod 2) (Fin 3 → ZMod 2) = 3 := Module.finrank_fin_fun (ZMod 2)
  have hcardF : Fintype.card (ZMod 2) = 2 := ZMod.card 2
  have hinf_bot : R.1 ⊓ R'.1 = ⊥ := by
    refine eq_bot_iff.mpr fun x ⟨hxR, hxR'⟩ ↦ ?_
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hxR
    obtain ⟨b, hb⟩ := Submodule.mem_span_singleton.mp hxR'
    have ha0 : a = 0 := by simpa using (congr_fun hb 0).symm
    simp [ha0]
  have hk0 : Module.finrank (ZMod 2) ↥(R.1 ⊓ R'.1) = 0 := by
    rw [hinf_bot, finrank_bot]
  have hcount :
      (by classical exact #(Finset.univ.filter fun C : Grassmann.Slice (ZMod 2) (Fin 3 → ZMod 2) 2 ↦
          R.1 ≤ C.1 ∧ Module.finrank (ZMod 2) ↥(C.1 ⊓ R'.1) = 0)) = 2 := by
    rw [card_slice_superset_inf_eq_of_le (by decide) (by omega) R R' (by omega) (by decide)
      (by omega)]
    dsimp only
    rw [hdimV, hcardF, hk0]
    decide
  exact ⟨hdimV, hcardF, hk0, hcount, by decide, by rw [hcount]; decide⟩

/-- Concrete witness on `V = Fin 3 → ZMod 2` (`q = 2, n = 3`) with `i = 0, k = 1, r = 1, c = 2`
(`0 ≤ i ≤ k ≤ r ≤ c`) and coordinate planes `C = span {e₀, e₁}` and `C' = span {e₀, e₂}`: their
intersection has dimension `1`, the literal `C'.1 ≤ R.1` count of `1`-dimensional subspaces
containing `C'` and meeting `C` in dimension `0` equals `0`, whereas both the repaired `R.1 ≤ C'.1`
count and the expression `qBinom 2 1 0 * qBinom 2 (2 - 1) (1 - 0) * 2 ^ ((1 - 0) * (1 - 0))`
evaluate to `2`. -/
theorem counterexample_lemma32_printed_superset :
    let C : Grassmann.Slice (ZMod 2) (Fin 3 → ZMod 2) 2 :=
      ⟨Submodule.span (ZMod 2) {Pi.single 0 1, Pi.single 1 1}, by
        rw [Submodule.span_insert, Submodule.finrank_sup_span_singleton,
          finrank_span_singleton (by simp)]
        intro h
        obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp h
        simpa using congr_fun ha 1⟩
    let C' : Grassmann.Slice (ZMod 2) (Fin 3 → ZMod 2) 2 :=
      ⟨Submodule.span (ZMod 2) {Pi.single 0 1, Pi.single 2 1}, by
        rw [Submodule.span_insert, Submodule.finrank_sup_span_singleton,
          finrank_span_singleton (by simp)]
        intro h
        obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp h
        simpa using congr_fun ha 2⟩
    Module.finrank (ZMod 2) ↥(C.1 ⊓ C'.1) = 1 ∧
      (by classical exact #(Finset.univ.filter fun R : Grassmann.Slice (ZMod 2) (Fin 3 → ZMod 2) 1 ↦
          C'.1 ≤ R.1 ∧ Module.finrank (ZMod 2) ↥(R.1 ⊓ C.1) = 0)) = 0 ∧
      (by classical exact #(Finset.univ.filter fun R : Grassmann.Slice (ZMod 2) (Fin 3 → ZMod 2) 1 ↦
          R.1 ≤ C'.1 ∧ Module.finrank (ZMod 2) ↥(R.1 ⊓ C.1) = 0)) = 2 ∧
      qBinom 2 1 0 * qBinom 2 (2 - 1) (1 - 0) * 2 ^ ((1 - 0) * (1 - 0)) = 2 ∧
      (by classical exact #(Finset.univ.filter fun R : Grassmann.Slice (ZMod 2) (Fin 3 → ZMod 2) 1 ↦
          C'.1 ≤ R.1 ∧ Module.finrank (ZMod 2) ↥(R.1 ⊓ C.1) = 0)) ≠
        qBinom 2 1 0 * qBinom 2 (2 - 1) (1 - 0) * 2 ^ ((1 - 0) * (1 - 0)) := by
  intro C C'
  classical
  have hk1 : Module.finrank (ZMod 2) ↥(C.1 ⊓ C'.1) = 1 := by
    let L : Submodule (ZMod 2) (Fin 3 → ZMod 2) := Submodule.span (ZMod 2) {Pi.single 0 1}
    have hL_le : L ≤ C.1 ⊓ C'.1 :=
      le_inf (Submodule.span_mono (by simp)) (Submodule.span_mono (by simp))
    have hdimL : Module.finrank (ZMod 2) L = 1 := finrank_span_singleton (by simp)
    have hle1 : Module.finrank (ZMod 2) L ≤ Module.finrank (ZMod 2) ↥(C.1 ⊓ C'.1) :=
      Submodule.finrank_mono hL_le
    have hltC : Module.finrank (ZMod 2) ↥(C.1 ⊓ C'.1) < Module.finrank (ZMod 2) C.1 := by
      refine Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne inf_le_left fun heq ↦ ?_)
      have hker : C'.1 ≤ LinearMap.ker (LinearMap.proj (1 : Fin 3)) :=
        Submodule.span_le.mpr (by simp [Set.insert_subset_iff])
      have he1C : Pi.single (1 : Fin 3) (1 : ZMod 2) ∈ C.1 :=
        Submodule.subset_span (by simp)
      have he1ker : Pi.single (1 : Fin 3) (1 : ZMod 2) ∈
          LinearMap.ker (LinearMap.proj (1 : Fin 3)) :=
        hker ((heq ▸ he1C).2)
      simp at he1ker
    have hCdim : Module.finrank (ZMod 2) C.1 = 2 := C.2
    omega
  have hsup0 :
      (by classical exact #(Finset.univ.filter fun R : Grassmann.Slice (ZMod 2) (Fin 3 → ZMod 2) 1 ↦
          C'.1 ≤ R.1 ∧ Module.finrank (ZMod 2) ↥(R.1 ⊓ C.1) = 0)) = 0 := by
    rw [card_eq_zero, filter_eq_empty_iff]
    intro R _ ⟨hC'R, _⟩
    have hdim := Submodule.finrank_mono hC'R
    rw [C'.2, R.2] at hdim
    omega
  have hsub2 :
      (by classical exact #(Finset.univ.filter fun R : Grassmann.Slice (ZMod 2) (Fin 3 → ZMod 2) 1 ↦
          R.1 ≤ C'.1 ∧ Module.finrank (ZMod 2) ↥(R.1 ⊓ C.1) = 0)) = 2 := by
    rw [card_slice_subset_inf_eq (by decide) C C']
    dsimp only
    rw [ZMod.card 2, hk1]
    decide
  have hform : qBinom 2 1 0 * qBinom 2 (2 - 1) (1 - 0) * 2 ^ ((1 - 0) * (1 - 0)) = 2 := by decide
  exact ⟨hk1, hsup0, hsub2, hform, by rw [hsup0, hform]; decide⟩

end Counterexamples

end Papers.arxiv_2305_12929
