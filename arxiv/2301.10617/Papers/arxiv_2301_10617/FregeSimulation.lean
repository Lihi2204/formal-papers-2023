module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jan Krajíček, "Extended Nullstellensatz
   proof systems", arXiv:2301.10617v3, https://arxiv.org/abs/2301.10617, DOI:
   https://doi.org/10.1090/proc/16709. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_10617.Prerequisites.Logic.ProofComplexity.FregePigeonhole
public import Papers.arxiv_2301_10617.FregeBasisSimulation
public import Papers.arxiv_2301_10617.FregeConnectiveFlattening
public import Papers.arxiv_2301_10617.Pigeonhole
public import Papers.arxiv_2301_10617.PseudoSolutionApplications

import Papers.arxiv_2301_10617.FregeStepSimulation
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.List.Dedup
import Mathlib.Data.List.FinRange
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Section 5 (Part 4b): $F_\ell(\mathrm{MOD}_p)$ Simulation and Pigeonhole Equivalence

This module completes the formalization of Section 5 of Jan Krajíček,
*"Extended Nullstellensatz proof systems"* (`arXiv:2301.10617v3`):

- **Lemma 5.1 & depth `4` vs `7` analysis**: `php_frege_equivalence` (at depth `7`
  over `demorganFrege` on `negPHPSystem`), `php_frege_equivalence_of_complete` (extending
  mutual derivability via `FregeBasisSimulation` to every implicationally complete
  `F_calc : FregeCalculus` at constant depth `ℓ ≥ 7` and polynomial size `O(p^4 n^16)`),
  `errata_modp_biconditional_depth_ge_six`, and `errata_php_frege_depth_four_impossible`.
- **Theorem 5.2 (`frege_modp_to_ens_simulation`, Eq. (9)) & polylogarithmic
  corollaries (`frege_modp_to_ens_polylog`, `no_poly_frege_modp_of_pseudoSolution`)**: simulation
  of bounded-depth $F_\ell(\mathrm{MOD}_p)$-refutations by Stratified Extended Nullstellensatz
  (`ENS`) with extension count $|\mathcal{E}| \le 2 (\mathrm{size}(\pi) + 1)^2$, stratification
  depth $\ell + 2$, degree $O((h+1)^{\ell+1}) = (O(1) + \log \mathrm{size}(\pi))^{O(\ell)}$ at
  minimal $2 S_{\mathrm{ub}}^2 \le e^{h/p}$, and super-polynomial size lower bounds from
  pseudo-solutions (with `errata_frege_steps_vs_size_unbounded` documenting `steps` vs `size`).

## Main declarations

- `Papers.arxiv_2301_10617.php_frege_equivalence`,
  `Papers.arxiv_2301_10617.php_frege_equivalence_of_complete`,
  `Papers.arxiv_2301_10617.errata_php_frege_depth_four_impossible`,
  `Papers.arxiv_2301_10617.errata_modp_biconditional_depth_ge_six`.
- `Papers.arxiv_2301_10617.frege_modp_to_ens_simulation`,
  `Papers.arxiv_2301_10617.frege_modp_to_ens_polylog`,
  `Papers.arxiv_2301_10617.no_poly_frege_modp_of_pseudoSolution`,
  `Papers.arxiv_2301_10617.errata_frege_steps_vs_size_unbounded`.

## Source correspondence

- `main.tex` (Section 5, lines 805–846): `php_frege_equivalence`,
  `php_frege_equivalence_of_complete` (Lemma 5.1), and `MOD_p` depth threshold.
- `main.tex` (Section 5, Theorem 5.2, Eq. (9),
  lines 852–885): `frege_modp_to_ens_simulation`, `frege_modp_to_ens_polylog`, and
  `no_poly_frege_modp_of_pseudoSolution`.

## Formalization Notes

- **Biconditional $\mathrm{MOD}_p$-axiom depth (`main.tex:819–826, 842–846`)**: the literal
  biconditional schema `(c)` has `ModPFormula.depth ≥ 6 > 4`
  (`errata_modp_biconditional_depth_ge_six`), so `negPHPFormula` is unprovable from
  `negPHPPolyFormulaSet` at depth `4` (`errata_php_frege_depth_four_impossible`) and Lemma 5.1
  holds at depth `7` in `demorganFrege` (`php_frege_equivalence`) and at constant depth `ℓ ≥ 7`
  in every implicationally complete `F_calc` (`php_frege_equivalence_of_complete`).
- **Steps vs. syntactic size in Theorem 5.2 (`main.tex:858, 862, 876`)**: tree-like/list
  Frege step count $\pi.\mathrm{steps}$ and syntactic formula size $\pi.\mathrm{size}$ are
  mutually unbounded (`errata_frege_steps_vs_size_unbounded`); simulation uses $\pi.\mathrm{size}$.
-/

public section

namespace Papers.arxiv_2301_10617

open ProofComplexity

section MainSimulation

private lemma totalDegree_X_le_one'' {R : Type*} [CommRing R] {σ : Type*} (x : σ) :
    (MvPolynomial.X x : MvPolynomial σ R).totalDegree ≤ 1 := by
  rw [MvPolynomial.X]
  simpa using MvPolynomial.totalDegree_monomial_le (Finsupp.single x 1) (1 : R)

private lemma levelsPolys_eq {p h : ℕ} {σ τ : Type*}
    (levels : List (List (ExtensionBlock p σ τ h))) :
    levelsPolys levels =
      let _ := Classical.decEq (MvPolynomial (σ ⊕ τ) (ZMod p))
      (levels.flatten.map ExtensionBlock.polys).foldr (· ∪ ·) ∅ := rfl

private lemma levelsExtVars_eq {p h : ℕ} {σ τ : Type*}
    (levels : List (List (ExtensionBlock p σ τ h))) :
    levelsExtVars levels =
      let _ := Classical.decEq τ
      (levels.flatten.map ExtensionBlock.usedExtVars).foldr (· ∪ ·) ∅ := rfl

private lemma mem_foldr_union_iff' {α : Type*} [DecidableEq α]
    {L : List (Finset α)} {x : α} :
    x ∈ L.foldr (· ∪ ·) ∅ ↔ ∃ s ∈ L, x ∈ s := by
  induction L with
  | nil => simp
  | cons _ _ ih => simp [ih]

private lemma inNSIdeal_mono_levels {p h : ℕ} {σ τ : Type*}
    {F : Finset (MvPolynomial σ (ZMod p))}
    {levels₀ : List (List (ExtensionBlock p σ τ h))}
    (top : List (ExtensionBlock p σ τ h)) {d : ℕ} {f : MvPolynomial (σ ⊕ τ) (ZMod p)}
    (hf : InNSIdeal F levels₀ d f) :
    InNSIdeal F (levels₀ ++ [top]) d f := by
  classical
  obtain ⟨SF, SE, SR, cF, cE, cR, hSF, hSE, hSR, heq, hdF, hdE, hdR⟩ := hf
  refine ⟨SF, SE, SR, cF, cE, cR, hSF, ?_, ?_, heq, hdF, hdE, hdR⟩
  · intro E hE
    have h1 := hSE hE
    rw [levelsPolys_eq] at h1 ⊢
    obtain ⟨s, hs, hEs⟩ :=
      (@mem_foldr_union_iff' _ (Classical.decEq (MvPolynomial (σ ⊕ τ) (ZMod p))) _ _).mp
        (by convert h1)
    obtain ⟨B, hB, rfl⟩ := List.mem_map.mp hs
    exact (@mem_foldr_union_iff' _ (Classical.decEq (MvPolynomial (σ ⊕ τ) (ZMod p))) _ _).mpr
      ⟨B.polys, List.mem_map_of_mem (List.flatten_append ▸ List.mem_append_left _ hB), hEs⟩
  · intro r hr
    have h1 := hSR hr
    rw [levelsExtVars_eq] at h1 ⊢
    obtain ⟨s, hs, hrs⟩ :=
      (@mem_foldr_union_iff' _ (Classical.decEq τ) _ _).mp (by convert h1)
    obtain ⟨B, hB, rfl⟩ := List.mem_map.mp hs
    exact (@mem_foldr_union_iff' _ (Classical.decEq τ) _ _).mpr
      ⟨B.usedExtVars, List.mem_map_of_mem (List.flatten_append ▸ List.mem_append_left _ hB), hrs⟩

private noncomputable def prefBlock {F_calc : FregeCalculus} {p ℓ h : ℕ}
    {σ : Type*} [DecidableEq σ]
    {F : Finset (MvPolynomial σ (ZMod p))}
    (π : ModPFregeProof F_calc p
      (@Finset.image _ _ (Classical.decEq _) (polyToModPFormula p) F) ℓ)
    (F_vars : Finset σ) {N : ℕ} (hN : N = π.size + π.steps + 2)
    (idxOf : ModPFormula p σ → Fin N)
    (s : ℕ) (hs : s ≤ π.lines.length) :
    ExtensionBlock p σ (Fin N × Fin h × Fin N) h where
  arity := s
  g := fun j ↦ 1 - formulaPoly F_vars idxOf (π.lines[j.1]'(lt_of_lt_of_le j.isLt hs))
  extVar := fun u j ↦
    (⟨π.size + s, by
      have hs_steps : s ≤ π.steps := by rw [ModPFregeProof.steps_def]; exact hs
      omega⟩,
      u,
      ⟨j.1, by
        have hj_steps : j.1 < π.steps := by
          rw [ModPFregeProof.steps_def]; exact lt_of_lt_of_le j.isLt hs
        omega⟩)
  extVar_injective := fun _ _ _ _ heq ↦ by
    have h1 := Prod.mk.inj heq
    have h2 := Prod.mk.inj h1.2
    exact ⟨h2.1, Fin.ext (Fin.mk.inj h2.2)⟩

private noncomputable def topLevelOfProof {F_calc : FregeCalculus} {p ℓ h : ℕ}
    {σ : Type*} [DecidableEq σ]
    {F : Finset (MvPolynomial σ (ZMod p))}
    (π : ModPFregeProof F_calc p
      (@Finset.image _ _ (Classical.decEq _) (polyToModPFormula p) F) ℓ)
    (F_vars : Finset σ) {N : ℕ} (hN : N = π.size + π.steps + 2)
    (idxOf : ModPFormula p σ → Fin N) :
    List (ExtensionBlock p σ (Fin N × Fin h × Fin N) h) :=
  (List.finRange π.lines.length).map fun idx : Fin π.lines.length ↦
    prefBlock π F_vars hN idxOf (idx.1 + 1) (Nat.succ_le_of_lt idx.isLt)

private lemma prefBlock_fst {F_calc : FregeCalculus} {p ℓ h : ℕ}
    {σ : Type*} [DecidableEq σ]
    {F : Finset (MvPolynomial σ (ZMod p))}
    {π : ModPFregeProof F_calc p
      (@Finset.image _ _ (Classical.decEq _) (polyToModPFormula p) F) ℓ}
    {F_vars : Finset σ} {N : ℕ} {hN : N = π.size + π.steps + 2}
    {idxOf : ModPFormula p σ → Fin N} {s : ℕ} {hs : s ≤ π.lines.length}
    {r : Fin N × Fin h × Fin N} (hr : r ∈ (prefBlock (h := h) π F_vars hN idxOf s hs).usedExtVars) :
    r.1.1 = π.size + s := by
  obtain ⟨u, j, rfl⟩ := ExtensionBlock.mem_usedExtVars_iff.mp hr
  rfl

private lemma block_getElem_eq_strat {p h : ℕ} {σ τ : Type*}
    {l₁ l₂ : List (ExtensionBlock p σ τ h)} (hl : l₁ = l₂)
    {i : ℕ} (hi : i < l₁.length) (j : Fin l₁[i].arity)
    (r : τ) (hr : Sum.inr r ∈ (l₁[i].g j).vars) :
    ∃ j' : Fin (l₂[i]'(hl ▸ hi)).arity,
      Sum.inr r ∈ ((l₂[i]'(hl ▸ hi)).g j').vars := by
  subst hl; exact ⟨j, hr⟩

private lemma block_getElem_mem_usedExtVars {p h : ℕ} {σ τ : Type*}
    {l₁ l₂ : List (ExtensionBlock p σ τ h)} (hl : l₁ = l₂)
    {k : ℕ} (hk : k < l₂.length) {r : τ}
    (hr : r ∈ l₂[k].usedExtVars) :
    r ∈ (l₁[k]'(hl ▸ hk)).usedExtVars := by
  subst hl; exact hr

private lemma getElem_congr_list {α : Type*} {l₁ l₂ : List α} (hl : l₁ = l₂)
    {i : ℕ} (hi : i < l₁.length) :
    l₁[i] = l₂[i]'(hl ▸ hi) := by
  subst hl; rfl

private lemma mem_getElem_of_eq {α : Type*} {l₁ l₂ : List (List α)} (hl : l₁ = l₂)
    {i : ℕ} (hi : i < l₁.length) {x : α} (hx : x ∈ l₁[i]) :
    x ∈ l₂[i]'(hl ▸ hi) := by
  subst hl; exact hx

private lemma topLevelOfProof_getElem {F_calc : FregeCalculus} {p ℓ h : ℕ}
    {σ : Type*} [DecidableEq σ] {F : Finset (MvPolynomial σ (ZMod p))}
    (π : ModPFregeProof F_calc p
      (@Finset.image _ _ (Classical.decEq _) (polyToModPFormula p) F) ℓ)
    (F_vars : Finset σ) {N : ℕ} (hN : N = π.size + π.steps + 2)
    (idxOf : ModPFormula p σ → Fin N)
    {i : ℕ} (hi : i < (topLevelOfProof (h := h) π F_vars hN idxOf).length) :
    (topLevelOfProof (h := h) π F_vars hN idxOf)[i] =
      prefBlock (h := h) π F_vars hN idxOf (i + 1)
        (Nat.succ_le_of_lt (by simpa [topLevelOfProof] using hi)) := by
  dsimp only [topLevelOfProof] at hi ⊢
  simp

private lemma prefBlock_eq_vars {F_calc : FregeCalculus} {p ℓ h : ℕ}
    {σ : Type*} [DecidableEq σ] {F : Finset (MvPolynomial σ (ZMod p))}
    {π : ModPFregeProof F_calc p
      (@Finset.image _ _ (Classical.decEq _) (polyToModPFormula p) F) ℓ}
    {F_vars : Finset σ} {N : ℕ} {hN : N = π.size + π.steps + 2}
    {idxOf : ModPFormula p σ → Fin N} {B_blk : ExtensionBlock p σ (Fin N × Fin h × Fin N) h}
    {i : ℕ} (hi_len : i < π.lines.length)
    (hB : B_blk = prefBlock (h := h) π F_vars hN idxOf (i + 1) (Nat.succ_le_of_lt hi_len))
    (j : Fin B_blk.arity) (r : Fin N × Fin h × Fin N)
    (hr : Sum.inr r ∈ (B_blk.g j).vars) :
    ∃ (k : ℕ) (hk : k < π.lines.length),
      Sum.inr r ∈ (formulaPoly (h := h) F_vars idxOf π.lines[k]).vars := by
  classical
  subst hB
  have hj_lt : j.1 < i + 1 := j.isLt
  let hk_line := lt_of_lt_of_le hj_lt (Nat.succ_le_of_lt hi_len)
  refine ⟨j.1, hk_line, ?_⟩
  have hr₁ : Sum.inr r ∈
      (1 - formulaPoly (h := h) F_vars idxOf (π.lines[j.1]'hk_line)).vars := hr
  have hr₂ : Sum.inr r ∈
      (1 : MvPolynomial (σ ⊕ (Fin N × Fin h × Fin N)) (ZMod p)).vars ∪
        (formulaPoly (h := h) F_vars idxOf (π.lines[j.1]'hk_line)).vars :=
    @MvPolynomial.vars_sub_subset (ZMod p) (σ ⊕ (Fin N × Fin h × Fin N)) _
      (1 : MvPolynomial (σ ⊕ (Fin N × Fin h × Fin N)) (ZMod p))
      (formulaPoly (h := h) F_vars idxOf (π.lines[j.1]'hk_line)) _ (Sum.inr r) hr₁
  rcases Finset.mem_union.mp hr₂ with h1_v | hf_v
  · simp at h1_v
  · exact hf_v

private lemma mem_levelsPolys_append {p h : ℕ} {σ τ : Type*}
    {levels₀ : List (List (ExtensionBlock p σ τ h))}
    {top : List (ExtensionBlock p σ τ h)}
    {B_blk : ExtensionBlock p σ τ h} (hB : B_blk ∈ (levels₀ ++ [top]).flatten)
    (j : Fin B_blk.arity) :
    companionExtPoly B_blk.g B_blk.extVar j ∈ levelsPolys (levels₀ ++ [top]) := by
  classical
  rw [levelsPolys_eq]
  exact (@mem_foldr_union_iff' _ (Classical.decEq (MvPolynomial (σ ⊕ τ) (ZMod p))) _ _).mpr
    ⟨B_blk.polys, List.mem_map_of_mem hB, ExtensionBlock.mem_polys_iff.mpr ⟨j, rfl⟩⟩

private theorem frege_modp_to_ens_levels_ok (F_calc : FregeCalculus) (p ℓ h : ℕ) [Fact p.Prime]
    {σ : Type*} [DecidableEq σ] [DecidableEq (ModPFormula p σ)]
    (F : Finset (MvPolynomial σ (ZMod p)))
    (π : ModPFregeProof F_calc p
      (@Finset.image _ _ (Classical.decEq _) (polyToModPFormula p) F) ℓ)
    (SubList : List (ModPFormula p σ)) (hSubList : SubList = (subformulasList π.lines).dedup)
    (N : ℕ) (hN : N = π.size + π.steps + 2)
    (hSub_len : SubList.length ≤ π.size)
    (idxOf : ModPFormula p σ → Fin N)
    (hidxOf : idxOf = fun φ ↦ ⟨SubList.idxOf φ,
      by have := List.idxOf_le_length (l := SubList) (a := φ); omega⟩)
    (levels₀ : List (List (ExtensionBlock p σ (Fin N × Fin h × Fin N) h)))
    (hlevels₀_def : levels₀ =
      levelsOfSubList (ℓ := ℓ) (h := h) (F.biUnion MvPolynomial.vars) SubList idxOf)
    (hsub_closed : ∀ {ψ χ : ModPFormula p σ}, ψ ∈ SubList → χ ∈ subformulas ψ → χ ∈ SubList)
    (hsub_size : ∀ φ ∈ SubList, φ.size < N)
    (hmem_SubList : ∀ ψ ∈ π.lines, ψ ∈ SubList) :
    let top := topLevelOfProof (h := h) π (F.biUnion MvPolynomial.vars) hN idxOf
    let levels := levels₀ ++ [top]
    levels.length = ℓ + 2 ∧
      AreLevelsStratified levels ∧
      (levelsPolys levels).card ≤ 2 * (π.size + 1) ^ 2 ∧
      ∀ E ∈ levelsPolys levels, E.totalDegree ≤ transDegBound p h (ℓ + 1) := by
  classical
  intro top levels
  let F_vars : Finset σ := F.biUnion MvPolynomial.vars
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  have hSub_nodup : SubList.Nodup := hSubList ▸ List.nodup_dedup _
  have hidx_val : ∀ φ, (idxOf φ).1 = SubList.idxOf φ := fun φ ↦ by rw [hidxOf]
  have hidx_inj : ∀ {φ₁ φ₂ : ModPFormula p σ},
      φ₁ ∈ SubList → φ₂ ∈ SubList → idxOf φ₁ = idxOf φ₂ → φ₁ = φ₂ := by
    intro φ₁ φ₂ h1 h2 heq
    have hval : SubList.idxOf φ₁ = SubList.idxOf φ₂ := by
      simpa only [hidx_val] using congrArg Fin.val heq
    calc φ₁ = SubList[SubList.idxOf φ₁]'(List.idxOf_lt_length_iff.mpr h1) :=
          (List.getElem_idxOf (List.idxOf_lt_length_iff.mpr h1)).symm
      _ = SubList[SubList.idxOf φ₂]'(List.idxOf_lt_length_iff.mpr h2) := by simp [hval]
      _ = φ₂ := List.getElem_idxOf (List.idxOf_lt_length_iff.mpr h2)
  have hlevels₀_len : levels₀.length = ℓ + 1 :=
    hlevels₀_def ▸ levelsOfSubList_length F_vars SubList idxOf
  have hstrat₀ : AreLevelsStratified levels₀ :=
    hlevels₀_def ▸ levelsOfSubList_stratified F_vars SubList idxOf hSub_nodup (@hidx_inj)
      (@hsub_closed)
  have hlen : levels.length = ℓ + 2 := by simp [levels, hlevels₀_len]
  have htop_idx : ∀ t (ht : t < levels.length), t = ℓ + 1 → levels[t] = top := fun t _ ht_eq ↦ by
    subst ht_eq; simp [levels, hlevels₀_len]
  have hbot_get : ∀ t (ht : t < levels₀.length),
      levels[t]'(by simp [levels]; omega) = levels₀[t] := fun t ht ↦ by
    dsimp [levels]; exact List.getElem_append_left ht
  have hbot_fst : ∀ {t : ℕ} (ht : t < levels₀.length) {i : ℕ} (hi : i < (levels₀[t]).length)
      {r : Fin N × Fin h × Fin N}, r ∈ (levels₀[t][i]).usedExtVars → r.1.1 < π.size := by
    intro t ht i hi r hr
    have hm : levels₀[t][i] ∈ (levelsOfSubList (ℓ := ℓ) (h := h) F_vars SubList idxOf).flatten := by
      rw [← hlevels₀_def]; exact List.mem_flatten.mpr ⟨levels₀[t], List.getElem_mem ht,
        List.getElem_mem hi⟩
    obtain ⟨φ, hφ_sub, _, hB_eq⟩ := (mem_levelsOfSubList_iff _).mp hm
    rw [blockOf_fst hB_eq hr, hidx_val]
    exact lt_of_lt_of_le (List.idxOf_lt_length_iff.mpr hφ_sub) hSub_len
  have htop_fst : ∀ {i : ℕ} (hi : i < top.length) {r : Fin N × Fin h × Fin N},
      r ∈ top[i].usedExtVars → r.1.1 = π.size + (i + 1) := by
    intro i hi r hr
    have hi_len : i < π.lines.length := by simpa [top, topLevelOfProof] using hi
    have hget : top[i] =
        prefBlock (h := h) π F_vars hN idxOf (i + 1) (Nat.succ_le_of_lt hi_len) :=
      topLevelOfProof_getElem π F_vars hN idxOf hi
    rw [hget] at hr
    exact prefBlock_fst hr
  have hstrat : AreLevelsStratified levels := by
    refine ⟨?_, ?_⟩
    · intro t₁ ht₁ t₂ ht₂ i₁ hi₁ i₂ hi₂ hne
      by_cases h1 : t₁ < levels₀.length <;> by_cases h2 : t₂ < levels₀.length
      · have hhi₁ : i₁ < (levels₀[t₁]).length := by simpa [hbot_get t₁ h1] using hi₁
        have hhi₂ : i₂ < (levels₀[t₂]).length := by simpa [hbot_get t₂ h2] using hi₂
        have hd0 := hstrat₀.1 t₁ h1 t₂ h2 i₁ hhi₁ i₂ hhi₂ hne
        rw [Finset.disjoint_left] at hd0 ⊢
        intro r hr₁ hr₂
        exact hd0 (block_getElem_mem_usedExtVars (hbot_get t₁ h1).symm hi₁ hr₁)
          (block_getElem_mem_usedExtVars (hbot_get t₂ h2).symm hi₂ hr₂)
      · have ht₂_eq : t₂ = ℓ + 1 := by simp [levels, hlevels₀_len] at ht₂ h2; omega
        have hhi₁ : i₁ < (levels₀[t₁]).length := by simpa [hbot_get t₁ h1] using hi₁
        have hhi₂ : i₂ < top.length := by simpa [htop_idx t₂ ht₂ ht₂_eq] using hi₂
        rw [Finset.disjoint_left]
        intro r hr₁ hr₂
        have ha := hbot_fst h1 hhi₁ (block_getElem_mem_usedExtVars (hbot_get t₁ h1).symm hi₁ hr₁)
        have hb :=
          htop_fst hhi₂ (block_getElem_mem_usedExtVars (htop_idx t₂ ht₂ ht₂_eq).symm hi₂ hr₂)
        omega
      · have ht₁_eq : t₁ = ℓ + 1 := by simp [levels, hlevels₀_len] at ht₁ h1; omega
        have hhi₁ : i₁ < top.length := by simpa [htop_idx t₁ ht₁ ht₁_eq] using hi₁
        have hhi₂ : i₂ < (levels₀[t₂]).length := by simpa [hbot_get t₂ h2] using hi₂
        rw [Finset.disjoint_left]
        intro r hr₁ hr₂
        have ha :=
          htop_fst hhi₁ (block_getElem_mem_usedExtVars (htop_idx t₁ ht₁ ht₁_eq).symm hi₁ hr₁)
        have hb := hbot_fst h2 hhi₂ (block_getElem_mem_usedExtVars (hbot_get t₂ h2).symm hi₂ hr₂)
        omega
      · have ht₁_eq : t₁ = ℓ + 1 := by simp [levels, hlevels₀_len] at ht₁ h1; omega
        have ht₂_eq : t₂ = ℓ + 1 := by simp [levels, hlevels₀_len] at ht₂ h2; omega
        have hne_i : i₁ ≠ i₂ := fun h ↦ hne (Prod.ext (ht₁_eq.trans ht₂_eq.symm) h)
        have hhi₁ : i₁ < top.length := by simpa [htop_idx t₁ ht₁ ht₁_eq] using hi₁
        have hhi₂ : i₂ < top.length := by simpa [htop_idx t₂ ht₂ ht₂_eq] using hi₂
        rw [Finset.disjoint_left]
        intro r hr₁ hr₂
        have ha :=
          htop_fst hhi₁ (block_getElem_mem_usedExtVars (htop_idx t₁ ht₁ ht₁_eq).symm hi₁ hr₁)
        have hb :=
          htop_fst hhi₂ (block_getElem_mem_usedExtVars (htop_idx t₂ ht₂ ht₂_eq).symm hi₂ hr₂)
        omega
    · intro t ht i hi j r hr
      by_cases h1 : t < levels₀.length
      · have hhi : i < (levels₀[t]).length := by simpa [hbot_get t h1] using hi
        obtain ⟨j', hr'⟩ := block_getElem_eq_strat (hbot_get t h1) hi j r hr
        obtain ⟨s, hs, k, hk, hmem⟩ := hstrat₀.2 t h1 i hhi j' r hr'
        have hks : k < (levels[s]'(by simp [levels]; omega)).length := by
          simpa [hbot_get s (hs.trans h1)] using hk
        exact ⟨s, hs, k, hks,
          block_getElem_mem_usedExtVars (hbot_get s (hs.trans h1)) hk hmem⟩
      · have ht_eq : t = ℓ + 1 := by simp [levels, hlevels₀_len] at ht h1; omega
        have hhi : i < top.length := by simpa [htop_idx t ht ht_eq] using hi
        have hi_len : i < π.lines.length := by simpa [top, topLevelOfProof] using hhi
        have heq_b : levels[t][i] =
            prefBlock (h := h) π F_vars hN idxOf (i + 1) (Nat.succ_le_of_lt hi_len) :=
          (getElem_congr_list (htop_idx t ht ht_eq) hi).trans
            (topLevelOfProof_getElem π F_vars hN idxOf hhi)
        obtain ⟨k_ln, hk_ln, hr''⟩ := prefBlock_eq_vars hi_len heq_b j r hr
        have hline_mem := List.getElem_mem hk_ln
        obtain ⟨χ, hχ_sub, hχ_d, B₂, hB₂, hrB₂⟩ :=
          formulaPoly_inr_vars F_vars SubList idxOf (@hsub_closed) _ _ le_rfl
            (hmem_SubList _ hline_mem) r hr''
        have hχ_le : χ.depth ≤ ℓ := le_trans hχ_d (π.depth_le _ hline_mem)
        have hχ_lt : χ.depth < t := by rw [ht_eq]; omega
        have hB₂_mem : B₂ ∈ levels₀[χ.depth]'(by rw [hlevels₀_len]; omega) := by
          have hmem_l : B₂ ∈
              (levelsOfSubList (ℓ := ℓ) (h := h) F_vars SubList idxOf)[χ.depth]'(by
                rw [levelsOfSubList_length]; omega) := by
            rw [levelsOfSubList_getElem F_vars SubList idxOf χ.depth (by omega)]
            exact List.mem_filterMap.mpr
              ⟨χ, List.mem_filter.mpr ⟨hχ_sub, beq_iff_eq.mpr rfl⟩, hB₂⟩
          exact mem_getElem_of_eq hlevels₀_def.symm _ hmem_l
        obtain ⟨k, hk, hBk⟩ := List.mem_iff_getElem.mp hB₂_mem
        have hks : k < (levels[χ.depth]'(by rw [hlen]; omega)).length := by
          simpa [hbot_get χ.depth (by rw [hlevels₀_len]; omega)] using hk
        exact ⟨χ.depth, hχ_lt, k, hks,
          block_getElem_mem_usedExtVars (hbot_get χ.depth (by rw [hlevels₀_len]; omega)) hk
            (hBk ▸ hrB₂)⟩
  have hextCard : (levelsPolys levels).card ≤ 2 * (π.size + 1) ^ 2 := by
    have hlevels_sub : levelsPolys levels ⊆ levelsPolys levels₀ ∪ levelsPolys [top] := by
      intro E hE
      rw [levelsPolys_eq] at hE
      obtain ⟨s, hs, hEs⟩ :=
        (@mem_foldr_union_iff' _ (Classical.decEq (MvPolynomial (σ ⊕ _) (ZMod p))) _ _).mp
          (by convert hE)
      obtain ⟨B, hB, rfl⟩ := List.mem_map.mp hs
      rw [List.flatten_append, List.flatten_singleton, List.mem_append] at hB
      rcases hB with hB₀ | hBt
      · refine Finset.mem_union_left _ ?_
        rw [levelsPolys_eq]
        exact (@mem_foldr_union_iff' _ (Classical.decEq _) _ _).mpr
          ⟨B.polys, List.mem_map_of_mem hB₀, hEs⟩
      · refine Finset.mem_union_right _ ?_
        rw [levelsPolys_eq]
        exact (@mem_foldr_union_iff' _ (Classical.decEq _) _ _).mpr
          ⟨B.polys, List.mem_map_of_mem (List.flatten_singleton ▸ hBt), hEs⟩
    have hcard₀ : (levelsPolys levels₀).card ≤ (π.size + 1) ^ 2 := by
      have hlen_sub : SubList.length ≤ π.size + 1 := by omega
      have hsub_sz_s : ∀ φ ∈ SubList, φ.size < π.size + 1 := fun φ hφ ↦ by
        have hmem_l : φ ∈ subformulasList π.lines := List.mem_dedup.mp (hSubList ▸ hφ)
        calc φ.size ≤ ModPFormula.sizeList π.lines := subformulasList_mem_size_le π.lines hmem_l
          _ = π.size := ModPFormula.sizeList_eq_sum_map π.lines
          _ < π.size + 1 := Nat.lt_succ_self _
      let idxOf₀ : ModPFormula p σ → Fin (π.size + 1) := fun φ ↦
        ⟨SubList.idxOf φ, Nat.lt_succ_of_le (List.idxOf_le_length.trans hSub_len)⟩
      let decode₀ (pair : Fin (π.size + 1) × Fin (π.size + 1)) :
          MvPolynomial (σ ⊕ (Fin N × Fin h × Fin N)) (ZMod p) :=
        if h1 : pair.1.1 < SubList.length then
          match blockOf F_vars idxOf SubList[pair.1.1] with
          | some B_blk =>
            if h2 : pair.2.1 < B_blk.arity then
              companionExtPoly B_blk.g B_blk.extVar ⟨pair.2.1, h2⟩
            else 0
          | none => 0
        else 0
      have hsub_img : levelsPolys levels₀ ⊆
          (Finset.univ : Finset (Fin (π.size + 1) × Fin (π.size + 1))).image decode₀ := by
        intro E hE
        rw [levelsPolys_eq] at hE
        obtain ⟨s, hs, hEs⟩ :=
          (@mem_foldr_union_iff' _ (Classical.decEq _) _ _).mp (by convert hE)
        obtain ⟨B_blk, hB_mem, rfl⟩ := List.mem_map.mp hs
        obtain ⟨j, rfl⟩ := B_blk.mem_polys_iff.mp hEs
        rw [hlevels₀_def] at hB_mem
        obtain ⟨φ, hφ_sub, _, hB_eq⟩ := (mem_levelsOfSubList_iff B_blk).mp hB_mem
        have hB_arity : B_blk.arity < π.size + 1 :=
          lt_of_le_of_lt (blockOf_arity_le_size hB_eq) (hsub_sz_s φ hφ_sub)
        refine Finset.mem_image.mpr
          ⟨(idxOf₀ φ, ⟨j.1, lt_trans j.isLt hB_arity⟩), Finset.mem_univ _, ?_⟩
        have hlt1' : (idxOf₀ φ).1 < SubList.length := List.idxOf_lt_length_iff.mpr hφ_sub
        have hget1' : SubList[(idxOf₀ φ).1] = φ := by
          simp only [idxOf₀]; exact List.getElem_idxOf hlt1'
        dsimp only [decode₀]
        rw [dite_eq_left hlt1']
        simp only [hget1']
        rw [hB_eq]
        exact dite_eq_left j.isLt
      calc (levelsPolys levels₀).card
          ≤ ((Finset.univ : Finset (Fin (π.size + 1) × Fin (π.size + 1))).image decode₀).card :=
            Finset.card_le_card hsub_img
        _ ≤ (Finset.univ : Finset (Fin (π.size + 1) × Fin (π.size + 1))).card :=
            Finset.card_image_le
        _ = (π.size + 1) ^ 2 := by simp [Fintype.card_prod]; ring
    have hcard_top : (levelsPolys [top]).card ≤ (π.size + 1) ^ 2 := by
      let decode_t (pair : Fin (π.lines.length + 1) × Fin (π.lines.length + 1)) :
          MvPolynomial (σ ⊕ (Fin N × Fin h × Fin N)) (ZMod p) :=
        if h1 : pair.1.1 < π.lines.length then
          if h2 : pair.2.1 < pair.1.1 + 1 then
            let B_blk := prefBlock (h := h) π F_vars hN idxOf (pair.1.1 + 1)
              (Nat.succ_le_of_lt h1)
            companionExtPoly B_blk.g B_blk.extVar ⟨pair.2.1, h2⟩
          else 0
        else 0
      have hsub_t : levelsPolys [top] ⊆
          (Finset.univ : Finset (Fin (π.lines.length + 1) × Fin (π.lines.length + 1))).image
            decode_t := by
        intro E hE
        rw [levelsPolys_eq] at hE
        obtain ⟨s, hs, hEs⟩ :=
          (@mem_foldr_union_iff' _ (Classical.decEq _) _ _).mp (by convert hE)
        obtain ⟨B_blk, hB_mem, rfl⟩ := List.mem_map.mp hs
        rw [List.flatten_singleton] at hB_mem
        obtain ⟨idx, rfl⟩ := by simpa [top, topLevelOfProof] using hB_mem
        obtain ⟨j, rfl⟩ := (prefBlock (h := h) π F_vars hN idxOf (idx.1 + 1)
          (Nat.succ_le_of_lt idx.isLt)).mem_polys_iff.mp (by convert hEs)
        have hj_lt : j.1 < idx.1 + 1 := j.isLt
        refine Finset.mem_image.mpr
          ⟨(⟨idx.1, Nat.lt_succ_of_lt idx.isLt⟩, ⟨j.1, lt_trans hj_lt (Nat.succ_lt_succ idx.isLt)⟩),
            Finset.mem_univ _, ?_⟩
        dsimp only [decode_t]
        rw [dite_eq_left idx.isLt, dite_eq_left hj_lt]
      have hlen_le_sz : π.lines.length ≤ π.size := by
        rw [ModPFregeProof.size_def]
        generalize π.lines = ls
        induction ls with
        | nil => simp
        | cons ψ ls ih =>
          simp only [List.length_cons, List.map_cons, List.sum_cons]
          have h1 : 1 ≤ ψ.size := ψ.size_pos
          omega
      calc (levelsPolys [top]).card
          ≤ ((Finset.univ : Finset (Fin (π.lines.length + 1) × Fin (π.lines.length + 1))).image
              decode_t).card := Finset.card_le_card hsub_t
        _ ≤ (Finset.univ : Finset (Fin (π.lines.length + 1) × Fin (π.lines.length + 1))).card :=
            Finset.card_image_le
        _ = (π.lines.length + 1) ^ 2 := by simp [Fintype.card_prod]; ring
        _ ≤ (π.size + 1) ^ 2 := Nat.pow_le_pow_left (Nat.add_le_add_right hlen_le_sz 1) 2
    calc (levelsPolys levels).card
        ≤ (levelsPolys levels₀ ∪ levelsPolys [top]).card := Finset.card_le_card hlevels_sub
      _ ≤ (levelsPolys levels₀).card + (levelsPolys [top]).card := Finset.card_union_le _ _
      _ ≤ (π.size + 1) ^ 2 + (π.size + 1) ^ 2 := Nat.add_le_add hcard₀ hcard_top
      _ = 2 * (π.size + 1) ^ 2 := by ring
  have hE_deg : ∀ E ∈ levelsPolys levels, E.totalDegree ≤ transDegBound p h (ℓ + 1) := by
    intro E hE
    rw [levelsPolys_eq] at hE
    obtain ⟨s, hs, hEs⟩ :=
      (@mem_foldr_union_iff' _ (Classical.decEq _) _ _).mp (by convert hE)
    obtain ⟨B_blk, hB_mem, rfl⟩ := List.mem_map.mp hs
    rw [List.flatten_append, List.flatten_singleton, List.mem_append] at hB_mem
    rcases hB_mem with hB₀ | hBt
    · have hE₀ : E ∈ levelsPolys levels₀ := by
        rw [levelsPolys_eq]
        exact (@mem_foldr_union_iff' _ (Classical.decEq _) _ _).mpr
          ⟨B_blk.polys, List.mem_map_of_mem hB₀, hEs⟩
      rw [hlevels₀_def] at hE₀
      exact (levelsOfSubList_poly_deg_le F_vars SubList idxOf (@hsub_closed) hsub_size hE₀).trans
        (transDegBound_mono (Nat.le_succ ℓ))
    · obtain ⟨idx, rfl⟩ := by simpa [top, topLevelOfProof] using hBt
      let B₀ := prefBlock (h := h) π F_vars hN idxOf (idx.1 + 1) (Nat.succ_le_of_lt idx.isLt)
      obtain ⟨j, rfl⟩ := B₀.mem_polys_iff.mp (by convert hEs)
      have hg_deg : ∀ k : Fin B₀.arity,
          (B₀.g k).totalDegree ≤ transDegBound p h ℓ := fun k ↦ by
        refine (MvPolynomial.totalDegree_sub _ _).trans (max_le (by simp) ?_)
        have hmem_l := List.getElem_mem (lt_of_lt_of_le k.isLt (Nat.succ_le_of_lt idx.isLt))
        exact (formulaPoly_totalDegree_le F_vars SubList idxOf (@hsub_closed) hsub_size _
          _ le_rfl (hmem_SubList _ hmem_l)).trans (transDegBound_mono (π.depth_le _ hmem_l))
      change (companionExtPoly B₀.g B₀.extVar j).totalDegree ≤ transDegBound p h (ℓ + 1)
      rw [companionExtPoly_def]
      refine (MvPolynomial.totalDegree_mul _ _).trans ?_
      have hprod : (∏ u : Fin h, companionFactor B₀.g B₀.extVar u).totalDegree ≤
          h * (1 + transDegBound p h ℓ) := by
        refine (MvPolynomial.totalDegree_finsetProd Finset.univ _).trans ?_
        calc ∑ u : Fin h, (companionFactor B₀.g B₀.extVar u).totalDegree
            ≤ ∑ _u : Fin h, (1 + transDegBound p h ℓ) := by
              refine Finset.sum_le_sum fun u _ ↦
                (MvPolynomial.totalDegree_sub _ _).trans (max_le (by simp) ?_)
              refine MvPolynomial.totalDegree_finsetSum_le fun k _ ↦
                (MvPolynomial.totalDegree_mul _ _).trans ?_
              exact Nat.add_le_add (totalDegree_X_le_one'' _) (hg_deg k)
          _ = h * (1 + transDegBound p h ℓ) := by simp
      have h1B : 1 ≤ transDegBound p h ℓ := transDegBound_pos p h ℓ
      have hstep : transDegBound p h (ℓ + 1) = (p + 1) * (h + 1) * transDegBound p h ℓ :=
        transDegBound_succ p h ℓ
      calc (B₀.g j).totalDegree + (∏ u : Fin h, companionFactor B₀.g B₀.extVar u).totalDegree
          ≤ transDegBound p h ℓ + h * (1 + transDegBound p h ℓ) := Nat.add_le_add (hg_deg j) hprod
        _ ≤ (h + 1) * (1 + transDegBound p h ℓ) := by nlinarith
        _ ≤ (h + 1) * (2 * transDegBound p h ℓ) := Nat.mul_le_mul_left (h + 1) (by omega)
        _ ≤ (p + 1) * (h + 1) * transDegBound p h ℓ := by nlinarith
        _ = transDegBound p h (ℓ + 1) := hstep.symm
  exact ⟨hlen, hstrat, hextCard, hE_deg⟩

private noncomputable def prefDisj {F_calc : FregeCalculus} {p ℓ h : ℕ}
    {σ : Type*} [DecidableEq σ]
    {F : Finset (MvPolynomial σ (ZMod p))}
    (π : ModPFregeProof F_calc p
      (@Finset.image _ _ (Classical.decEq _) (polyToModPFormula p) F) ℓ)
    (F_vars : Finset σ) {N : ℕ} (hN : N = π.size + π.steps + 2)
    (idxOf : ModPFormula p σ → Fin N) :
    (s : ℕ) → s ≤ π.lines.length → MvPolynomial (σ ⊕ (Fin N × Fin h × Fin N)) (ZMod p)
  | 0, _ => 0
  | s + 1, hs =>
    let B₀ := prefBlock (h := h) π F_vars hN idxOf (s + 1) hs
    disjPoly B₀.g B₀.extVar

private noncomputable def prefPolys {F_calc : FregeCalculus} {p ℓ h : ℕ}
    {σ : Type*} [DecidableEq σ]
    {F : Finset (MvPolynomial σ (ZMod p))}
    (π : ModPFregeProof F_calc p
      (@Finset.image _ _ (Classical.decEq _) (polyToModPFormula p) F) ℓ)
    (F_vars : Finset σ) {N : ℕ} (hN : N = π.size + π.steps + 2)
    (idxOf : ModPFormula p σ → Fin N) (s : ℕ) (hs : s ≤ π.lines.length) :
    MvPolynomial (σ ⊕ (Fin N × Fin h × Fin N)) (ZMod p) :=
  1 - prefDisj π F_vars hN idxOf s hs

private lemma prefBlock_factor_totalDegree_le {p m h : ℕ} {σ τ : Type*}
    (g : Fin m → MvPolynomial (σ ⊕ τ) (ZMod p)) (r : Fin h → Fin m → τ)
    {B : ℕ} (hhB : h ≤ B) (hg : ∀ k : Fin m, (g k).totalDegree ≤ B)
    (u : Fin h) (j : Fin m) :
    ((∏ v ∈ Finset.univ.filter (fun v : Fin h ↦ v.1 < u.1), companionFactor g r v) *
      MvPolynomial.X (Sum.inr (r u j))).totalDegree ≤ (h + 1) * B := by
  classical
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  have hprod : (∏ v ∈ Finset.univ.filter (fun v : Fin h ↦ v.1 < u.1),
      companionFactor g r v).totalDegree ≤ (h - 1) * (1 + B) := by
    refine (MvPolynomial.totalDegree_finsetProd _ _).trans ?_
    calc ∑ v ∈ Finset.univ.filter (fun v : Fin h ↦ v.1 < u.1),
            (companionFactor g r v).totalDegree
        ≤ ∑ _v ∈ Finset.univ.filter (fun v : Fin h ↦ v.1 < u.1), (1 + B) := by
          refine Finset.sum_le_sum fun v _ ↦
            (MvPolynomial.totalDegree_sub _ _).trans (max_le (by simp) ?_)
          refine MvPolynomial.totalDegree_finsetSum_le fun k _ ↦
            (MvPolynomial.totalDegree_mul _ _).trans ?_
          exact Nat.add_le_add (totalDegree_X_le_one'' _) (hg k)
      _ = (Finset.univ.filter (fun v : Fin h ↦ v.1 < u.1)).card * (1 + B) := by simp
      _ ≤ (h - 1) * (1 + B) := by
          refine Nat.mul_le_mul_right _ ?_
          have hsub : (Finset.univ.filter (fun v : Fin h ↦ v.1 < u.1)).image Fin.val ⊆
              Finset.range (h - 1) := fun x hx ↦ by
            obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hx
            have := (Finset.mem_filter.mp hv).2; have := u.isLt
            exact Finset.mem_range.mpr (by omega)
          calc (Finset.univ.filter (fun v : Fin h ↦ v.1 < u.1)).card
              = ((Finset.univ.filter (fun v : Fin h ↦ v.1 < u.1)).image Fin.val).card :=
                (Finset.card_image_of_injective _ Fin.val_injective).symm
            _ ≤ (Finset.range (h - 1)).card := Finset.card_le_card hsub
            _ = h - 1 := Finset.card_range _
  have hX := totalDegree_X_le_one'' (R := ZMod p) (Sum.inr (r u j) : σ ⊕ τ)
  have h1h : 1 ≤ h := Fin.pos u
  have hhm : (h - 1) * (1 + B) + 1 ≤ h * (1 + B) := by
    have : (h - 1) * (1 + B) + (1 + B) = h * (1 + B) := by
      calc (h - 1) * (1 + B) + (1 + B) = ((h - 1) + 1) * (1 + B) := by ring
        _ = h * (1 + B) := by rw [Nat.sub_add_cancel h1h]
    omega
  calc (∏ v ∈ Finset.univ.filter (fun v : Fin h ↦ v.1 < u.1),
          companionFactor g r v).totalDegree +
        (MvPolynomial.X (Sum.inr (r u j))).totalDegree
      ≤ (h - 1) * (1 + B) + 1 := Nat.add_le_add hprod hX
    _ ≤ h * (1 + B) := hhm
    _ = h * B + h := by ring
    _ ≤ h * B + B := Nat.add_le_add_left hhB (h * B)
    _ = (h + 1) * B := by ring

private theorem frege_modp_to_ens_inNSIdeal (F_calc : FregeCalculus) (p ℓ h : ℕ) [Fact p.Prime]
    {σ : Type*} [DecidableEq σ] [DecidableEq (ModPFormula p σ)]
    (F : Finset (MvPolynomial σ (ZMod p)))
    (hF_bool : ∀ f ∈ F, ∀ x ∈ f.vars, booleanAxiom x ∈ F)
    (π : ModPFregeProof F_calc p
      (@Finset.image _ _ (Classical.decEq _) (polyToModPFormula p) F) ℓ)
    (href : π.IsRefutation)
    (SubList : List (ModPFormula p σ)) (hSubList : SubList = (subformulasList π.lines).dedup)
    (N : ℕ) (hN : N = π.size + π.steps + 2)
    (idxOf : ModPFormula p σ → Fin N)
    (levels₀ : List (List (ExtensionBlock p σ (Fin N × Fin h × Fin N) h)))
    (hlevels₀_def : levels₀ =
      levelsOfSubList (ℓ := ℓ) (h := h) (F.biUnion MvPolynomial.vars) SubList idxOf)
    (hsub_closed : ∀ {ψ χ : ModPFormula p σ}, ψ ∈ SubList → χ ∈ subformulas ψ → χ ∈ SubList)
    (hsub_size : ∀ φ ∈ SubList, φ.size < N) :
    let top := topLevelOfProof (h := h) π (F.biUnion MvPolynomial.vars) hN idxOf
    InNSIdeal F (levels₀ ++ [top])
      ((F.sup MvPolynomial.totalDegree + 8 * p +
        3 * (calcMaxVar F_calc + calcSize F_calc) + 7) * transDegBound p h (ℓ + 1)) 1 := by
  let K := calcMaxVar F_calc + calcSize F_calc
  let d_F := F.sup MvPolynomial.totalDegree
  let B := transDegBound p h ℓ
  let B₁ := transDegBound p h (ℓ + 1)
  let F_vars : Finset σ := F.biUnion MvPolynomial.vars
  let top := topLevelOfProof (h := h) π F_vars hN idxOf
  let levels := levels₀ ++ [top]
  by_cases hℓ : ℓ = 0
  · exfalso
    subst hℓ
    have hidx : ∀ (k : ℕ) (hk : k < π.lines.length),
        (π.lines[k]).eval (fun _ : σ ↦ false) = true := by
      intro k
      induction k using Nat.strongRecOn with
      | ind k ih =>
        intro hk
        have hk_d : (π.lines[k]).depth ≤ 0 := π.depth_le _ (List.getElem_mem hk)
        rcases π.valid k hk with hhyp | hmod | ⟨r, _, ρ, hconcl, hprem⟩
        · obtain ⟨f, _, hfeq⟩ := (@Finset.mem_image _ _ (Classical.decEq _) _ _ _).mp hhyp
          have h1 : 1 ≤ (polyToModPFormula p f).depth := by
            rw [polyToModPFormula_def]; simp
          rw [hfeq] at h1; omega
        · exact hmod.eval_eq_true (fun _ : σ ↦ false)
        · rw [hconcl, DeMorganSchema.eval_inst]
          apply r.sound
          intro s hs
          obtain ⟨j, hjk, hj⟩ := hprem s hs
          have hjval := ih j hjk (lt_trans hjk hk)
          rwa [hj, DeMorganSchema.eval_inst] at hjval
    obtain ⟨k_bot, hk_bot, hbot_eq⟩ := List.mem_iff_getElem.mp href
    have hbot_t := hidx k_bot hk_bot
    rw [hbot_eq] at hbot_t
    simp at hbot_t
  have h1ℓ : 1 ≤ ℓ := Nat.pos_of_ne_zero hℓ
  have hhB : h ≤ B := by
    have h_step : h ≤ transDegBound p h 1 := by
      rw [transDegBound_succ]
      have h0 : 1 ≤ transDegBound p h 0 := transDegBound_pos p h 0
      calc h ≤ (p + 1) * (h + 1) := by nlinarith
        _ = (p + 1) * (h + 1) * 1 := (mul_one _).symm
        _ ≤ (p + 1) * (h + 1) * transDegBound p h 0 := Nat.mul_le_mul_left _ h0
    exact le_trans h_step (transDegBound_mono h1ℓ)
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  have hmem_SubList : ∀ ψ ∈ π.lines, ψ ∈ SubList := fun ψ hψ ↦
    hSubList ▸ List.mem_dedup.mpr (mem_subformulasList_of_mem hψ ψ (mem_subformulas_self ψ))
  have hdeg_fp : ∀ (sz : ℕ) (ψ : ModPFormula p σ),
      ψ.size ≤ sz → ψ ∈ SubList →
      (formulaPoly F_vars idxOf ψ).totalDegree ≤ transDegBound p h ψ.depth :=
    formulaPoly_totalDegree_le (h := h) F_vars SubList idxOf (@hsub_closed) hsub_size
  have hbool_fp : ∀ (sz : ℕ) (ψ : ModPFormula p σ),
      ψ.size ≤ sz → ψ ∈ SubList → ψ.depth ≤ ℓ →
      InNSIdeal F levels (2 * B)
        (formulaPoly F_vars idxOf ψ ^ 2 - formulaPoly F_vars idxOf ψ) := fun sz ψ hsz hψ hd ↦
    inNSIdeal_mono_levels top (hlevels₀_def ▸
      inNSIdeal_formulaPoly_bool (ℓ := ℓ) (h := h) F hF_bool SubList idxOf (@hsub_closed)
        hsub_size sz ψ hsz hψ hd)
  have hor_fp : ∀ (a b : ModPFormula p σ),
      a.or b ∈ SubList → (a.or b).depth ≤ ℓ →
      InNSIdeal F levels (4 * B)
        (formulaPoly F_vars idxOf (a.or b) -
          (formulaPoly F_vars idxOf a + formulaPoly F_vars idxOf b -
            formulaPoly F_vars idxOf a * formulaPoly F_vars idxOf b)) := fun a b hab hd ↦
    inNSIdeal_mono_levels top (hlevels₀_def ▸
      inNSIdeal_formulaPoly_or_sub (ℓ := ℓ) (h := h) F hF_bool SubList idxOf (@hsub_closed)
        hsub_size a b hab hd)
  have hand_fp : ∀ (a b : ModPFormula p σ),
      a.and b ∈ SubList → (a.and b).depth ≤ ℓ →
      InNSIdeal F levels (4 * B)
        (formulaPoly F_vars idxOf (a.and b) -
          formulaPoly F_vars idxOf a * formulaPoly F_vars idxOf b) := fun a b hab hd ↦
    inNSIdeal_mono_levels top (hlevels₀_def ▸
      inNSIdeal_formulaPoly_and_sub (ℓ := ℓ) (h := h) F hF_bool SubList idxOf (@hsub_closed)
        hsub_size a b hab hd)
  have hline_deg : ∀ {k : ℕ} (hk : k < π.lines.length),
      (1 - formulaPoly (h := h) F_vars idxOf π.lines[k]).totalDegree ≤ B := fun hk ↦
    (MvPolynomial.totalDegree_sub _ _).trans (max_le (by simp)
      ((hdeg_fp _ _ le_rfl (hmem_SubList _ (List.getElem_mem hk))).trans
        (transDegBound_mono (π.depth_le _ (List.getElem_mem hk)))))
  have htop_mem : ∀ (s : ℕ) (hs : s < π.lines.length) (j : Fin (s + 1)),
      companionExtPoly (prefBlock (h := h) π F_vars hN idxOf (s + 1) (Nat.succ_le_of_lt hs)).g
        (prefBlock (h := h) π F_vars hN idxOf (s + 1) (Nat.succ_le_of_lt hs)).extVar j ∈
        levelsPolys levels := by
    intro s hs j
    have hB_mem : prefBlock (h := h) π F_vars hN idxOf (s + 1) (Nat.succ_le_of_lt hs) ∈
        levels.flatten := by
      rw [List.flatten_append, List.flatten_singleton]
      exact List.mem_append_right _ (List.mem_map.mpr ⟨⟨s, hs⟩, List.mem_finRange _, rfl⟩)
    exact mem_levelsPolys_append hB_mem j
  have hE_deg : ∀ (s : ℕ) (hs : s < π.lines.length) (j : Fin (s + 1)),
      (companionExtPoly (prefBlock (h := h) π F_vars hN idxOf (s + 1) (Nat.succ_le_of_lt hs)).g
        (prefBlock (h := h) π F_vars hN idxOf (s + 1) (Nat.succ_le_of_lt hs)).extVar j).totalDegree
        ≤ (h + 2) * B := by
    intro s hs j
    let B₀ := prefBlock (h := h) π F_vars hN idxOf (s + 1) (Nat.succ_le_of_lt hs)
    change (companionExtPoly B₀.g B₀.extVar (⟨j.1, j.isLt⟩ : Fin B₀.arity)).totalDegree ≤
      (h + 2) * B
    rw [companionExtPoly_def]
    refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    have hg_j : (B₀.g ⟨j.1, j.isLt⟩).totalDegree ≤ B :=
      hline_deg (lt_of_lt_of_le j.isLt (Nat.succ_le_of_lt hs))
    have hprod : (∏ u : Fin h, companionFactor B₀.g B₀.extVar u).totalDegree ≤ h * (1 + B) := by
      refine (MvPolynomial.totalDegree_finsetProd Finset.univ _).trans ?_
      calc ∑ u : Fin h, (companionFactor B₀.g B₀.extVar u).totalDegree
          ≤ ∑ _u : Fin h, (1 + B) := by
            refine Finset.sum_le_sum fun u _ ↦
              (MvPolynomial.totalDegree_sub _ _).trans (max_le (by simp) ?_)
            refine MvPolynomial.totalDegree_finsetSum_le fun k _ ↦
              (MvPolynomial.totalDegree_mul _ _).trans ?_
            exact Nat.add_le_add (totalDegree_X_le_one'' _)
              (hline_deg (lt_of_lt_of_le k.isLt (Nat.succ_le_of_lt hs)))
        _ = h * (1 + B) := by simp
    calc (B₀.g ⟨j.1, j.isLt⟩).totalDegree +
          (∏ u : Fin h, companionFactor B₀.g B₀.extVar u).totalDegree
        ≤ B + h * (1 + B) := Nat.add_le_add hg_j hprod
      _ = B + h * B + h := by ring
      _ ≤ B + h * B + B := Nat.add_le_add_left hhB (B + h * B)
      _ = (h + 2) * B := by ring
  have hP_deg : ∀ (s : ℕ) (hs : s ≤ π.lines.length),
      (prefPolys (h := h) π F_vars hN idxOf s hs).totalDegree ≤ (h + 1) * B := by
    intro s hs
    cases s with
    | zero => simp [prefPolys, prefDisj]
    | succ s' =>
      dsimp only [prefPolys, prefDisj]
      refine (MvPolynomial.totalDegree_sub _ _).trans (max_le (by simp) ?_)
      refine (totalDegree_disjPoly_le _ _).trans ?_
      have hsup : (Finset.univ.sup fun j : Fin (s' + 1) ↦
          ((prefBlock (h := h) π F_vars hN idxOf (s' + 1) hs).g j).totalDegree) ≤ B :=
        Finset.sup_le fun j _ ↦ hline_deg (lt_of_lt_of_le j.isLt hs)
      calc h * (1 + Finset.univ.sup fun j ↦ _) ≤ h * (1 + B) :=
            Nat.mul_le_mul_left h (Nat.add_le_add_left hsup 1)
        _ = h * B + h := by ring
        _ ≤ h * B + B := Nat.add_le_add_left hhB (h * B)
        _ = (h + 1) * B := by ring
  have hpref_mul : ∀ (s : ℕ) (hs : s ≤ π.lines.length) (j : ℕ) (hj : j < s),
      InNSIdeal F levels ((h + 2) * B)
        ((1 - formulaPoly F_vars idxOf (π.lines[j]'(lt_of_lt_of_le hj hs))) *
          prefPolys (h := h) π F_vars hN idxOf s hs) := by
    intro s hs j hj
    cases s with
    | zero => omega
    | succ s' =>
      let B₀ := prefBlock (h := h) π F_vars hN idxOf (s' + 1) hs
      have hj_eq : (1 - formulaPoly (h := h) F_vars idxOf (π.lines[j]'(lt_of_lt_of_le hj hs))) *
          prefPolys (h := h) π F_vars hN idxOf (s' + 1) hs =
          companionExtPoly B₀.g B₀.extVar ⟨j, hj⟩ := by
        change B₀.g ⟨j, hj⟩ * (1 - disjPoly B₀.g B₀.extVar) =
          companionExtPoly B₀.g B₀.extVar ⟨j, hj⟩
        exact mul_one_sub_disjPoly B₀.g B₀.extVar ⟨j, hj⟩
      rw [hj_eq]
      exact (InNSIdeal.of_mem_levelsPolys (F := F)
        (htop_mem s' (Nat.succ_le_iff.mp hs) ⟨j, hj⟩)).mono
        (hE_deg s' (Nat.succ_le_iff.mp hs) ⟨j, hj⟩)
  let D_const := (d_F + 8 * p + 3 * K + 3 * h + 7) * B
  have htele : ∀ (s : ℕ) (hs1 : s + 1 ≤ π.lines.length),
      InNSIdeal F levels D_const
        (prefPolys (h := h) π F_vars hN idxOf s (Nat.le_of_succ_le hs1) -
          prefPolys (h := h) π F_vars hN idxOf (s + 1) hs1) := by
    intro s hs1
    have hs0 : s ≤ π.lines.length := Nat.le_of_succ_le hs1
    let Ps0 := prefPolys (h := h) π F_vars hN idxOf s hs0
    let Ps1 := prefPolys (h := h) π F_vars hN idxOf (s + 1) hs1
    let Ds0 := prefDisj (h := h) π F_vars hN idxOf s hs0
    let Ds1 := prefDisj (h := h) π F_vars hN idxOf (s + 1) hs1
    have hid : Ps0 - Ps1 = Ds1 * Ps0 - Ds0 * Ps1 := by
      dsimp only [Ps0, Ps1, prefPolys]; ring
    change InNSIdeal F levels D_const (Ps0 - Ps1)
    rw [hid]
    have hstep_s : InNSIdeal F levels ((d_F + 8 * p + 3 * K + 2 * h + 6) * B)
        ((1 - formulaPoly F_vars idxOf (π.lines[s]'hs1)) * Ps0) :=
      inNSIdeal_frege_step F_calc p ℓ h F hF_bool π F_vars rfl SubList idxOf levels
        (@hsub_closed) hmem_SubList hdeg_fp hbool_fp hor_fp hand_fp Ps0 (hP_deg s hs0) s hs1
        fun j hjk ↦ hpref_mul s hs0 j hjk
    have ht_left : InNSIdeal F levels D_const (Ds1 * Ps0) := by
      let B₁_blk := prefBlock (h := h) π F_vars hN idxOf (s + 1) hs1
      change InNSIdeal F levels D_const (disjPoly B₁_blk.g B₁_blk.extVar * Ps0)
      rw [disjPoly_eq_sum, Finset.sum_mul]
      refine InNSIdeal.finset_sum Finset.univ _ _ fun u _ ↦ ?_
      rw [Finset.sum_mul]
      refine InNSIdeal.finset_sum Finset.univ _ _ fun j _ ↦ ?_
      rw [mul_assoc]
      have hfac_deg := prefBlock_factor_totalDegree_le B₁_blk.g B₁_blk.extVar hhB
        (fun k ↦ hline_deg (lt_of_lt_of_le k.isLt hs1)) u j
      have hj_lt : j.1 < s + 1 := j.isLt
      have hgj_in : InNSIdeal F levels ((d_F + 8 * p + 3 * K + 2 * h + 6) * B)
          (B₁_blk.g j * Ps0) := by
        by_cases hjs : j.1 < s
        · have hgj_eq : B₁_blk.g j =
              1 - formulaPoly F_vars idxOf (π.lines[j.1]'(lt_of_lt_of_le hj_lt hs1)) := rfl
          rw [hgj_eq]
          exact (hpref_mul s hs0 j.1 hjs).mono (Nat.mul_le_mul_right B (by omega))
        · have hj_eq : j.1 = s := by omega
          have hgj_eq : B₁_blk.g j = 1 - formulaPoly F_vars idxOf (π.lines[s]'hs1) := by
            dsimp only [B₁_blk, prefBlock]; simp only [hj_eq]
          rw [hgj_eq]
          exact hstep_s
      refine (InNSIdeal.mul_left _ hgj_in).mono ?_
      have hsum_le : (h + 1) * B + (d_F + 8 * p + 3 * K + 2 * h + 6) * B = D_const := by
        dsimp only [D_const]; ring
      omega
    have ht_right : InNSIdeal F levels D_const (Ds0 * Ps1) := by
      cases s with
      | zero => simp [Ds0, prefDisj, InNSIdeal.zero]
      | succ s' =>
        let B₀_blk := prefBlock (h := h) π F_vars hN idxOf (s' + 1) hs0
        change InNSIdeal F levels D_const (disjPoly B₀_blk.g B₀_blk.extVar * Ps1)
        rw [disjPoly_eq_sum, Finset.sum_mul]
        refine InNSIdeal.finset_sum Finset.univ _ _ fun u _ ↦ ?_
        rw [Finset.sum_mul]
        refine InNSIdeal.finset_sum Finset.univ _ _ fun j _ ↦ ?_
        rw [mul_assoc]
        have hfac_deg := prefBlock_factor_totalDegree_le B₀_blk.g B₀_blk.extVar hhB
          (fun k ↦ hline_deg (lt_of_lt_of_le k.isLt hs0)) u j
        have hj_lt : j.1 < s' + 1 := j.isLt
        have hgj_eq : B₀_blk.g j =
            1 - formulaPoly F_vars idxOf (π.lines[j.1]'(lt_of_lt_of_le hj_lt hs0)) := rfl
        have hgj_in : InNSIdeal F levels ((h + 2) * B) (B₀_blk.g j * Ps1) := by
          rw [hgj_eq]
          exact hpref_mul (s' + 2) hs1 j.1 (Nat.lt_succ_of_lt hj_lt)
        refine (InNSIdeal.mul_left _ hgj_in).mono ?_
        have hsum_le : (h + 1) * B + (h + 2) * B ≤ D_const := by
          dsimp only [D_const]; nlinarith
        omega
    simpa [max_self] using InNSIdeal.sub ht_left ht_right
  obtain ⟨k_bot, hk_bot, hbot_eq⟩ := List.mem_iff_getElem.mp href
  let stepDiff (s : ℕ) : MvPolynomial (σ ⊕ (Fin N × Fin h × Fin N)) (ZMod p) :=
    if hs1 : s + 1 ≤ π.lines.length then
      prefPolys (h := h) π F_vars hN idxOf s (Nat.le_of_succ_le hs1) -
        prefPolys (h := h) π F_vars hN idxOf (s + 1) hs1
    else 0
  have hsum_tele : ∀ (m : ℕ) (hm : m ≤ π.lines.length),
      ∑ s ∈ Finset.range m, stepDiff s = 1 - prefPolys (h := h) π F_vars hN idxOf m hm := by
    intro m; induction m with
    | zero => intro _; simp [prefPolys, prefDisj]
    | succ m ih =>
      intro hm
      rw [Finset.sum_range_succ, ih (Nat.le_of_succ_le hm)]
      have hd_eq : stepDiff m =
          prefPolys (h := h) π F_vars hN idxOf m (Nat.le_of_succ_le hm) -
            prefPolys (h := h) π F_vars hN idxOf (m + 1) hm := dite_eq_left hm
      rw [hd_eq]; ring
  have hdiff_in : InNSIdeal F levels D_const
      (1 - prefPolys (h := h) π F_vars hN idxOf (k_bot + 1) (Nat.succ_le_of_lt hk_bot)) := by
    rw [← hsum_tele (k_bot + 1) (Nat.succ_le_of_lt hk_bot)]
    refine InNSIdeal.finset_sum (Finset.range (k_bot + 1)) _ _ fun s hs ↦ ?_
    have hsm : s < k_bot + 1 := Finset.mem_range.mp hs
    have hs1 : s + 1 ≤ π.lines.length := by omega
    rw [show stepDiff s =
      prefPolys (h := h) π F_vars hN idxOf s (Nat.le_of_succ_le hs1) -
        prefPolys (h := h) π F_vars hN idxOf (s + 1) hs1 from dite_eq_left hs1]
    exact htele s hs1
  have hbot_in : InNSIdeal F levels D_const
      (prefPolys (h := h) π F_vars hN idxOf (k_bot + 1) (Nat.succ_le_of_lt hk_bot)) := by
    have hm1 := hpref_mul (k_bot + 1) (Nat.succ_le_of_lt hk_bot) k_bot (Nat.lt_succ_self k_bot)
    have hfp0 : formulaPoly (h := h) F_vars idxOf π.lines[k_bot] = 0 := by
      rw [hbot_eq]; simp
    rw [hfp0, sub_zero, one_mul] at hm1
    exact hm1.mono (Nat.mul_le_mul_right B (by omega))
  have h1_Dconst : InNSIdeal F levels D_const 1 := by
    rw [show (1 : MvPolynomial (σ ⊕ (Fin N × Fin h × Fin N)) (ZMod p)) =
      (1 - prefPolys (h := h) π F_vars hN idxOf (k_bot + 1) (Nat.succ_le_of_lt hk_bot)) +
        prefPolys (h := h) π F_vars hN idxOf (k_bot + 1) (Nat.succ_le_of_lt hk_bot) by ring]
    simpa [max_self] using InNSIdeal.add hdiff_in hbot_in
  refine h1_Dconst.mono ?_
  have hB1 : B₁ = (p + 1) * (h + 1) * B := transDegBound_succ p h ℓ
  have h3p : 3 * (h + 1) ≤ (p + 1) * (h + 1) := Nat.mul_le_mul_right _ (by omega)
  have hD_le : d_F + 8 * p + 3 * K + 3 * h + 7 ≤
      (d_F + 8 * p + 3 * K + 7) * ((p + 1) * (h + 1)) := by nlinarith
  change D_const ≤ (d_F + 8 * p + 3 * K + 7) * B₁
  dsimp only [D_const]
  rw [hB1, ← mul_assoc]
  exact Nat.mul_le_mul_right B hD_le

private theorem frege_modp_to_ens_aux (F_calc : FregeCalculus) (p ℓ h : ℕ) [Fact p.Prime]
    (hh : 1 ≤ h) {σ : Type*} [DecidableEq σ] [DecidableEq (ModPFormula p σ)]
    (F : Finset (MvPolynomial σ (ZMod p)))
    (hF_bool : ∀ f ∈ F, ∀ x ∈ f.vars, booleanAxiom x ∈ F)
    (π : ModPFregeProof F_calc p
      (@Finset.image _ _ (Classical.decEq _) (polyToModPFormula p) F) ℓ)
    (href : π.IsRefutation)
    (SubList : List (ModPFormula p σ)) (hSubList : SubList = (subformulasList π.lines).dedup)
    (N : ℕ) (hN : N = π.size + π.steps + 2)
    (hSub_len : SubList.length ≤ π.size)
    (idxOf : ModPFormula p σ → Fin N)
    (hidxOf : idxOf = fun φ ↦ ⟨SubList.idxOf φ,
      by have := List.idxOf_le_length (l := SubList) (a := φ); omega⟩)
    (levels₀ : List (List (ExtensionBlock p σ (Fin N × Fin h × Fin N) h)))
    (hlevels₀_def : levels₀ =
      levelsOfSubList (ℓ := ℓ) (h := h) (F.biUnion MvPolynomial.vars) SubList idxOf) :
    let K := calcMaxVar F_calc + calcSize F_calc
    let d_F := F.sup MvPolynomial.totalDegree
    let B := transDegBound p h (ℓ + 1)
    ∃ (τ : Type) (_ : Fintype τ) (pf : ENSRefutation p τ F),
      pf.accuracy = h ∧
      pf.levels.length = ℓ + 2 ∧
      pf.extCard ≤ 2 * (π.size + 1) ^ 2 ∧
      (∀ E ∈ levelsPolys pf.levels, E.totalDegree ≤ B) ∧
      pf.degree ≤ (d_F + 8 * p + 3 * K + 7) * B := by
  intro K d_F B
  have hmem_SubList : ∀ ψ ∈ π.lines, ψ ∈ SubList := fun ψ hψ ↦
    hSubList ▸ List.mem_dedup.mpr (mem_subformulasList_of_mem hψ ψ (mem_subformulas_self ψ))
  have hsub_size : ∀ φ ∈ SubList, φ.size < N := by
    intro φ hφ
    have hmem_l : φ ∈ subformulasList π.lines := List.mem_dedup.mp (hSubList ▸ hφ)
    calc φ.size ≤ ModPFormula.sizeList π.lines := subformulasList_mem_size_le π.lines hmem_l
      _ = π.size := ModPFormula.sizeList_eq_sum_map π.lines
      _ < N := by omega
  have hsub_closed : ∀ {ψ χ : ModPFormula p σ},
      ψ ∈ SubList → χ ∈ subformulas ψ → χ ∈ SubList := by
    intro ψ χ hψ hχ
    rw [hSubList, List.mem_dedup] at hψ ⊢
    exact subformulasList_closed π.lines hψ hχ
  obtain ⟨hlevels_len, hstrat, hextCard_le, hE_deg_le⟩ :=
    frege_modp_to_ens_levels_ok F_calc p ℓ h F π SubList hSubList N hN hSub_len idxOf hidxOf
      levels₀ hlevels₀_def (@hsub_closed) hsub_size hmem_SubList
  have h1_in : InNSIdeal F
      (levels₀ ++ [topLevelOfProof (h := h) π (F.biUnion MvPolynomial.vars) hN idxOf])
      ((d_F + 8 * p + 3 * K + 7) * B) 1 :=
    frege_modp_to_ens_inNSIdeal F_calc p ℓ h F hF_bool π href SubList hSubList N hN idxOf
      levels₀ hlevels₀_def (@hsub_closed) hsub_size
  obtain ⟨ref, href_deg⟩ := h1_in.toNSRefutation
  exact ⟨Fin N × Fin h × Fin N, instFintypeProd (Fin N) (Fin h × Fin N),
    { accuracy := h
      one_le_accuracy := hh
      levels := levels₀ ++ [topLevelOfProof π (F.biUnion MvPolynomial.vars) hN idxOf]
      one_le_levels := by rw [hlevels_len]; omega
      stratified := hstrat
      refutation := ref },
    rfl, hlevels_len, hextCard_le, hE_deg_le, href_deg⟩

private lemma minimal_accuracy_two_sq_le_clog {p : ℕ} [Fact p.Prime] {S h : ℕ}
    (hmin : ∀ h' : ℕ, 1 ≤ h' → h' < h → Real.exp ((h' : ℝ) / (p : ℝ)) < 2 * (S : ℝ) ^ 2) :
    h ≤ 2 * p * Nat.clog 2 S + p := by
  have hp : p.Prime := Fact.out
  let m := 2 * Nat.clog 2 S + 1
  by_cases hh2 : h < 2
  · have := hp.two_le; omega
  · have hh1_pos : 1 ≤ h - 1 := by omega
    have hh1_lt : h - 1 < h := by omega
    have hlt := hmin (h - 1) hh1_pos hh1_lt
    have hS_le : (S : ℝ) ≤ (2 : ℝ) ^ Nat.clog 2 S := by
      exact_mod_cast Nat.le_pow_clog (by decide : 1 < 2) S
    have h2S2_le : 2 * (S : ℝ) ^ 2 ≤ (2 : ℝ) ^ m := by
      have hsq : (S : ℝ) ^ 2 ≤ ((2 : ℝ) ^ Nat.clog 2 S) ^ 2 :=
        pow_le_pow_left₀ (Nat.cast_nonneg S) hS_le 2
      have hpow_eq : ((2 : ℝ) ^ Nat.clog 2 S) ^ 2 = (2 : ℝ) ^ (2 * Nat.clog 2 S) := by
        rw [← pow_mul, mul_comm (Nat.clog 2 S) 2]
      have hmul2 : (2 : ℝ) * (2 : ℝ) ^ (2 * Nat.clog 2 S) = (2 : ℝ) ^ m := by
        dsimp only [m]; rw [pow_succ']
      linarith
    have h2_lt_exp1 : (2 : ℝ) < Real.exp 1 := by
      linarith [Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)]
    have hpow_le_exp : (2 : ℝ) ^ m ≤ Real.exp ((m : ℕ) : ℝ) := by
      calc (2 : ℝ) ^ m ≤ (Real.exp 1) ^ m := pow_le_pow_left₀ (by norm_num) h2_lt_exp1.le _
        _ = Real.exp ((m : ℝ) * 1) := (Real.exp_nat_mul 1 _).symm
        _ = Real.exp ((m : ℕ) : ℝ) := by rw [mul_one]
    have hexp_lt : Real.exp (((h - 1 : ℕ) : ℝ) / (p : ℝ)) < Real.exp ((m : ℕ) : ℝ) :=
      (hlt.trans_le h2S2_le).trans_le hpow_le_exp
    have hdiv_lt : ((h - 1 : ℕ) : ℝ) / (p : ℝ) < ((m : ℕ) : ℝ) := Real.exp_lt_exp.mp hexp_lt
    have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.pos
    have hmul_lt : ((h - 1 : ℕ) : ℝ) < (m * p : ℕ) := by
      rw [Nat.cast_mul]; exact (div_lt_iff₀ hp_pos).mp hdiv_lt
    have hnat_lt : h - 1 < m * p := Nat.cast_lt.mp hmul_lt
    have hrw : m * p = 2 * p * Nat.clog 2 S + p := by dsimp only [m]; ring
    omega

/-- Theorem 5.2 (`[BIKPRS, Thm. 6.7(1)]`, Section 5, `main.tex:852–885` & Eq. (9)):
let $\ell \ge 2$, let $\mathcal{F}$ be a finite polynomial system over $\mathbb{F}_p$ containing
$x^2 - x$ for every variable occurring in $\mathcal{F}$, and suppose $\mathcal{F}$ admits an
$F_\ell(\mathrm{MOD}_p)$-refutation $\pi$ of syntactic size $k = \mathrm{size}(\pi)$. (In
`main.tex:858, 862, 876`, the source states the size parameter $k$ as the step count
$\pi.\mathrm{steps}$; since list-based schematic proofs can grow exponentially in syntactic size
relative to step count — see `errata_frege_steps_vs_size_unbounded` — the formalization bounds by
syntactic size $\pi.\mathrm{size}$, matching the DAG/formula-size formulation of
`[BIKPRS, Thm. 6.7(1)]`.)
Then for every accuracy parameter $h \ge 1$, there exists a Stratified Extended Nullstellensatz
(`ENS`) refutation of $\mathcal{F}$ of accuracy $h$, extension count
$|\mathcal{E}| \le 2 (k + 1)^2$, stratification depth $\ell + 2$, and step-free refutation degree
at most $(d_F + 8 p + 3 K_F + 7) ((p + 1)(h + 1))^{\ell + 1}$,
where $K_F = \mathrm{calcMaxVar}(F_{\mathrm{calc}}) + \mathrm{calcSize}(F_{\mathrm{calc}})$. -/
theorem frege_modp_to_ens_simulation (F_calc : FregeCalculus) (p ℓ h : ℕ) [Fact p.Prime]
    (hh : 1 ≤ h) {σ : Type*}
    (F : Finset (MvPolynomial σ (ZMod p)))
    (hF_bool : ∀ f ∈ F, ∀ x ∈ f.vars, booleanAxiom x ∈ F)
    (π : ModPFregeProof F_calc p
      (@Finset.image _ _ (Classical.decEq _) (polyToModPFormula p) F) ℓ)
    (href : π.IsRefutation) :
    let K := calcMaxVar F_calc + calcSize F_calc
    let d_F := F.sup MvPolynomial.totalDegree
    let B := transDegBound p h (ℓ + 1)
    ∃ (τ : Type) (_ : Fintype τ) (pf : ENSRefutation p τ F),
      pf.accuracy = h ∧
      pf.levels.length = ℓ + 2 ∧
      pf.extCard ≤ 2 * (π.size + 1) ^ 2 ∧
      (∀ E ∈ levelsPolys pf.levels, E.totalDegree ≤ B) ∧
      pf.degree ≤ (d_F + 8 * p + 3 * K + 7) * B := by
  classical
  have hSub_len : (subformulasList π.lines).dedup.length ≤ π.size := by
    calc (subformulasList π.lines).dedup.length ≤ (subformulasList π.lines).length :=
          List.Sublist.length_le (List.dedup_sublist _)
      _ ≤ ModPFormula.sizeList π.lines := length_subformulasList_le π.lines
      _ = π.size := ModPFormula.sizeList_eq_sum_map π.lines
  exact @frege_modp_to_ens_aux F_calc p ℓ h _ hh σ (Classical.decEq σ)
    (Classical.decEq (ModPFormula p σ)) F hF_bool π href
    _ rfl _ rfl hSub_len _ rfl _ rfl

/-- Polylogarithmic-degree corollary of Theorem 5.2 (Section 5, `main.tex:875–885`):
choosing the minimal integer accuracy $h \ge 1$ such that $e^{h/p} \ge 2 S_{\mathrm{ub}}^2$ for
$S_{\mathrm{ub}} = 2 (\mathrm{size}(\pi) + 1)^2$ yields an `ENS`-refutation of $\mathcal{F}$ with
$2 |\mathcal{E}|^2 \le e^{h/p}$, $h \le 2 p \lceil \log_2 (2 (\mathrm{size}(\pi) + 1)^2) \rceil +
p$, stratification depth $\ell + 2$, and degree $(O(1) + \log \mathrm{size}(\pi))^{O(\ell)}$. -/
theorem frege_modp_to_ens_polylog (F_calc : FregeCalculus) (p ℓ : ℕ) [Fact p.Prime] {σ : Type*}
    (F : Finset (MvPolynomial σ (ZMod p)))
    (hF_bool : ∀ f ∈ F, ∀ x ∈ f.vars, booleanAxiom x ∈ F)
    (π : ModPFregeProof F_calc p
      (@Finset.image _ _ (Classical.decEq _) (polyToModPFormula p) F) ℓ)
    (href : π.IsRefutation) :
    let K := calcMaxVar F_calc + calcSize F_calc
    let d_F := F.sup MvPolynomial.totalDegree
    let S_ub := 2 * (π.size + 1) ^ 2
    ∃ (τ : Type) (_ : Fintype τ) (pf : ENSRefutation p τ F),
      2 * (pf.extCard : ℝ) ^ 2 ≤ Real.exp ((pf.accuracy : ℝ) / (p : ℝ)) ∧
      pf.accuracy ≤ 2 * p * Nat.clog 2 S_ub + p ∧
      pf.levels.length = ℓ + 2 ∧
      pf.extCard ≤ S_ub ∧
      pf.degree ≤ (d_F + 8 * p + 3 * K + 7) *
        transDegBound p (2 * p * Nat.clog 2 S_ub + p) (ℓ + 1) := by
  classical
  intro K d_F S_ub
  have hp : p.Prime := Fact.out
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.pos
  let P_h (h : ℕ) : Prop := 1 ≤ h ∧ 2 * (S_ub : ℝ) ^ 2 ≤ Real.exp ((h : ℝ) / (p : ℝ))
  have hex : ∃ h : ℕ, P_h h := by
    obtain ⟨m, hm⟩ := exists_nat_gt (2 * (S_ub : ℝ) ^ 2)
    let h := p * (m + 1)
    refine ⟨h, Nat.mul_pos hp.pos (Nat.succ_pos m), ?_⟩
    have hdiv : ((h : ℝ) / (p : ℝ)) = ((m + 1 : ℕ) : ℝ) := by
      dsimp only [h]; push_cast; field_simp [hp_pos.ne']
    rw [hdiv]
    have hexp_ge : ((m + 1 : ℕ) : ℝ) + 1 ≤ Real.exp ((m + 1 : ℕ) : ℝ) :=
      Real.add_one_le_exp _
    push_cast at hexp_ge ⊢
    linarith
  let h := Nat.find hex
  have hh_spec : P_h h := Nat.find_spec hex
  have hh_min : ∀ h' : ℕ, 1 ≤ h' → h' < h → Real.exp ((h' : ℝ) / (p : ℝ)) < 2 * (S_ub : ℝ) ^ 2 :=
    fun h' hh'1 hh'lt ↦ by
      by_contra hge
      push Not at hge
      exact Nat.find_min hex hh'lt ⟨hh'1, hge⟩
  have hh_le : h ≤ 2 * p * Nat.clog 2 S_ub + p :=
    minimal_accuracy_two_sq_le_clog hh_min
  obtain ⟨τ, instF, pf, hacc, hlen, hext_le, _, hdeg⟩ :=
    frege_modp_to_ens_simulation F_calc p ℓ h hh_spec.1 F hF_bool π href
  have hext_R : (pf.extCard : ℝ) ≤ (S_ub : ℝ) := by exact_mod_cast hext_le
  have hacc_R : 2 * (pf.extCard : ℝ) ^ 2 ≤ Real.exp ((pf.accuracy : ℝ) / (p : ℝ)) := by
    rw [hacc]
    calc 2 * (pf.extCard : ℝ) ^ 2 ≤ 2 * (S_ub : ℝ) ^ 2 := by nlinarith
      _ ≤ Real.exp ((h : ℝ) / (p : ℝ)) := hh_spec.2
  have htrans_mono : transDegBound p h (ℓ + 1) ≤
      transDegBound p (2 * p * Nat.clog 2 S_ub + p) (ℓ + 1) :=
    Nat.pow_le_pow_left (Nat.mul_le_mul_left (p + 1) (Nat.add_le_add_right hh_le 1)) _
  refine ⟨τ, instF, pf, hacc_R, hacc ▸ hh_le, hlen, hext_le,
    hdeg.trans (Nat.mul_le_mul_left _ htrans_mono)⟩

/-- Lower bound for bounded-depth $F_\ell(\mathrm{MOD}_p)$ from pseudo-solutions (Section 5,
lines 852–860): let $\ell \ge 2$, let $\mathcal{F}$ be a finite polynomial system over
$\mathbb{F}_p$ containing $x^2 - x$ for every variable occurring in $\mathcal{F}$, and suppose
$\mathcal{F}$ admits a $(d, e, \gamma)$-pseudo-solution $\Omega$ over $\mathbb{F}_p$. Then for
any $h \ge 1$ and $k \ge 1$ such that:
1. $(d_F + 8 p + 3 K_F + 7) ((p + 1)(h + 1))^{\ell + 1} \le d$,
2. $h + \lceil \log_2(2 (k + 1)^2) \rceil \le e$, and
3. $2 (k + 1)^2 e^{-h / p} < \gamma$,
no $F_\ell(\mathrm{MOD}_p)$-refutation of $\mathcal{F}$ can have syntactic size $\le k$ (the
syntactic-size formulation corresponding to `frege_modp_to_ens_simulation`; see
`errata_frege_steps_vs_size_unbounded`). -/
theorem no_poly_frege_modp_of_pseudoSolution (F_calc : FregeCalculus) (p ℓ h k d e : ℕ)
    [Fact p.Prime] (hh : 1 ≤ h) {σ : Type*}
    (F : Finset (MvPolynomial σ (ZMod p)))
    (hF_bool : ∀ f ∈ F, ∀ x ∈ f.vars, booleanAxiom x ∈ F)
    {γ : ℝ} {Ω : Finset (Design (ZMod p) F d)}
    (hps : IsPseudoSolution F d e γ Ω)
    (hdeg_bound :
      (F.sup MvPolynomial.totalDegree + 8 * p +
        3 * (calcMaxVar F_calc + calcSize F_calc) + 7) *
        transDegBound p h (ℓ + 1) ≤ d)
    (he_bound : h + Nat.clog 2 (2 * (k + 1) ^ 2) ≤ e)
    (hγ_bound : ((2 * (k + 1) ^ 2 : ℕ) : ℝ) * Real.exp (-((h : ℝ) / (p : ℝ))) < γ)
    (π : ModPFregeProof F_calc p
      (@Finset.image _ _ (Classical.decEq _) (polyToModPFormula p) F) ℓ)
    (href : π.IsRefutation) (hsize : π.size ≤ k) :
    False := by
  obtain ⟨τ, _, pf, hacc_eq, _, hext_le, _, hpf_deg⟩ :=
    frege_modp_to_ens_simulation F_calc p ℓ h hh F hF_bool π href
  have hdeg_le_d : pf.degree ≤ d := hpf_deg.trans hdeg_bound
  have hext_ub : pf.extCard ≤ 2 * (k + 1) ^ 2 :=
    hext_le.trans (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left (Nat.add_le_add_right hsize 1) 2))
  have hclog_le : Nat.clog 2 pf.extCard ≤ Nat.clog 2 (2 * (k + 1) ^ 2) :=
    Nat.clog_mono_right 2 hext_ub
  have he_le : pf.accuracy + Nat.clog 2 pf.extCard ≤ e := by rw [hacc_eq]; omega
  have hγ_lt : (pf.extCard : ℝ) * Real.exp (-((pf.accuracy : ℝ) / (p : ℝ))) < γ := by
    rw [hacc_eq]
    have hcard_le : (pf.extCard : ℝ) ≤ ((2 * (k + 1) ^ 2 : ℕ) : ℝ) := by exact_mod_cast hext_ub
    exact (mul_le_mul_of_nonneg_right hcard_le (Real.exp_pos _).le).trans_lt hγ_bound
  exact no_pseudoSolution_of_ens pf hdeg_le_d he_le hγ_lt hps

end MainSimulation

section PHPEquivalenceAndErrata

/-- Lemma 5.1 (repaired depth, `arXiv:2301.10617v3`, Section 5, `main.tex:842–846`):
for any prime `p` and `n : ℕ`, the propositional pigeonhole contradiction `negPHPFormula p n`
and the formula encoding of `negPHPSystem p n` are mutually derivable in `demorganFrege` at
alternating depth `7` by proofs of polynomial size `O(p^2 n^8)` (specifically `≤ 100 (p + 2)^2
(n + 2)^6` and `≤ 100 (p + 2)^2 (n + 2)^8`). Alternating depth `4` is impossible under the
literal biconditional $\mathrm{MOD}_p$-axioms (`errata_php_frege_depth_four_impossible`). -/
theorem php_frege_equivalence (p n : ℕ) [Fact p.Prime] :
    (∃ π₁ : ModPFregeProof demorganFrege p
        (@Finset.image _ _ (Classical.decEq _) (polyToModPFormula p) (negPHPSystem p n)) 7,
      π₁.Proves (negPHPFormula p n) ∧ π₁.size ≤ 100 * (p + 2) ^ 2 * (n + 2) ^ 6) ∧
    (∀ φ ∈ (@Finset.image _ _ (Classical.decEq _) (polyToModPFormula p) (negPHPSystem p n)),
      ∃ π₂ : ModPFregeProof demorganFrege p {negPHPFormula p n} 7,
        π₂.Proves φ ∧ π₂.size ≤ 100 * (p + 2) ^ 2 * (n + 2) ^ 8) := by
  have hset :
      (@Finset.image _ _ (Classical.decEq _) (polyToModPFormula p) (negPHPSystem p n)) =
        negPHPPolyFormulaSet p n :=
    (negPHPPolyFormulaSet_def p n).symm
  rw [hset]
  exact ⟨exists_proof_negPHPFormula_of_poly p n,
    fun φ hφ ↦ exists_proof_poly_of_negPHPFormula p n hφ⟩

/-- Lemma 5.1 for an arbitrary implicationally complete DeMorgan Frege calculus `F_calc`
(`arXiv:2301.10617v3`, Section 5, `main.tex:805, 842–846`): by compiling `demorganFrege` rules
into fixed-depth `F_calc`-derivations (`simulate_demorganFrege_of_complete`), there exist
constants `ℓ ≥ 7` and `C` depending only on `F_calc` such that `negPHPFormula p n` and the
formula encoding of `negPHPSystem p n` are mutually derivable in `F_calc` at alternating depth
`ℓ` with polynomial size `≤ C * (p + 2)^4 * (n + 2)^12` and `≤ C * (p + 2)^4 * (n + 2)^16`.
Together with `demorganFrege_isImplicationallyComplete`, this covers every standard complete
DeMorgan Frege basis `F` in `F(MOD_p)`. -/
theorem php_frege_equivalence_of_complete (F_calc : FregeCalculus)
    (hcomp : IsImplicationallyComplete F_calc) :
    ∃ ℓ C : ℕ, 7 ≤ ℓ ∧
      ∀ (p n : ℕ) [Fact p.Prime],
        (∃ π₁ : ModPFregeProof F_calc p
            (@Finset.image _ _ (Classical.decEq _) (polyToModPFormula p) (negPHPSystem p n)) ℓ,
          π₁.Proves (negPHPFormula p n) ∧ π₁.size ≤ C * (p + 2) ^ 4 * (n + 2) ^ 12) ∧
        (∀ φ ∈ (@Finset.image _ _ (Classical.decEq _) (polyToModPFormula p) (negPHPSystem p n)),
          ∃ π₂ : ModPFregeProof F_calc p {negPHPFormula p n} ℓ,
            π₂.Proves φ ∧ π₂.size ≤ C * (p + 2) ^ 4 * (n + 2) ^ 16) := by
  obtain ⟨D_max, C₀, hsim⟩ := simulate_demorganFrege_of_complete F_calc hcomp
  refine ⟨7 + D_max, C₀ * 101 ^ 2, Nat.le_add_right 7 D_max, ?_⟩
  intro p n hp
  obtain ⟨⟨π₁, hπ₁_proves, hπ₁_size⟩, hrev⟩ := php_frege_equivalence p n
  refine ⟨?_, ?_⟩
  · obtain ⟨π₁', hmem₁, hsz₁⟩ := hsim p 7 π₁
    refine ⟨π₁', hmem₁ _ hπ₁_proves, ?_⟩
    have hp2 : 1 ≤ (p + 2) ^ 2 * (n + 2) ^ 6 := Nat.mul_pos (by positivity) (by positivity)
    have hadd : 100 * (p + 2) ^ 2 * (n + 2) ^ 6 + (p + 2) ^ 2 * (n + 2) ^ 6 =
        101 * (p + 2) ^ 2 * (n + 2) ^ 6 := by ring
    have h1 : π₁.size + 1 ≤ 101 * (p + 2) ^ 2 * (n + 2) ^ 6 := by omega
    calc π₁'.size ≤ C₀ * (π₁.size + 1) ^ 2 := hsz₁
      _ ≤ C₀ * (101 * (p + 2) ^ 2 * (n + 2) ^ 6) ^ 2 :=
          Nat.mul_le_mul_left C₀ (Nat.pow_le_pow_left h1 2)
      _ = C₀ * 101 ^ 2 * (p + 2) ^ 4 * (n + 2) ^ 12 := by ring
  · intro φ hφ
    obtain ⟨π₂, hπ₂_proves, hπ₂_size⟩ := hrev φ hφ
    obtain ⟨π₂', hmem₂, hsz₂⟩ := hsim p 7 π₂
    refine ⟨π₂', hmem₂ _ hπ₂_proves, ?_⟩
    have hp2 : 1 ≤ (p + 2) ^ 2 * (n + 2) ^ 8 := Nat.mul_pos (by positivity) (by positivity)
    have hadd : 100 * (p + 2) ^ 2 * (n + 2) ^ 8 + (p + 2) ^ 2 * (n + 2) ^ 8 =
        101 * (p + 2) ^ 2 * (n + 2) ^ 8 := by ring
    have h2 : π₂.size + 1 ≤ 101 * (p + 2) ^ 2 * (n + 2) ^ 8 := by omega
    calc π₂'.size ≤ C₀ * (π₂.size + 1) ^ 2 := hsz₂
      _ ≤ C₀ * (101 * (p + 2) ^ 2 * (n + 2) ^ 8) ^ 2 :=
          Nat.mul_le_mul_left C₀ (Nat.pow_le_pow_left h2 2)
      _ = C₀ * 101 ^ 2 * (p + 2) ^ 4 * (n + 2) ^ 16 := by ring

/-- Depth-`4` impossibility witness for Lemma 5.1 (`arXiv:2301.10617v3`,
`main.tex:819–826, 842–846`): under any Frege calculus `F_calc` using only the canonical
$\mathrm{MOD}_p$-axioms (`IsModPAxiom`), no depth-`4` `F_4(MOD_p)` derivation from the
polynomial encoding of `negPHPSystem p n` can prove `negPHPFormula p n`. -/
theorem errata_php_frege_depth_four_impossible (F_calc : FregeCalculus) (p n : ℕ)
    [Fact p.Prime] :
    ¬ ∃ π : ModPFregeProof F_calc p
        (@Finset.image _ _ (Classical.decEq _) (polyToModPFormula p) (negPHPSystem p n)) 4,
      π.Proves (negPHPFormula p n) := by
  have hset :
      (@Finset.image _ _ (Classical.decEq _) (polyToModPFormula p) (negPHPSystem p n)) =
        negPHPPolyFormulaSet p n :=
    (negPHPPolyFormulaSet_def p n).symm
  rw [hset]
  exact not_exists_proof_negPHPFormula_of_poly_depth_le_five F_calc p n 4 (by decide)

/-- Witness for the inductive $\mathrm{MOD}_p$-axiom depth (`arXiv:2301.10617v3`, Section 5,
`main.tex:819–826`): the literal biconditional formula
$\mathrm{MOD}_{p,i}(\Gamma, \psi) \equiv ((\mathrm{MOD}_{p,i}(\Gamma) \wedge \neg\psi) \vee
(\mathrm{MOD}_{p,i-1}(\Gamma) \wedge \psi))$ always has `ModPFormula.depth ≥ 6 > 4`, even when
$\Gamma = \emptyset$ and $\psi$ is an atom. -/
theorem errata_modp_biconditional_depth_ge_six (p : ℕ) {σ : Type*} (i : ZMod p)
    (Γ : List (ModPFormula p σ)) (ψ : ModPFormula p σ) :
    4 < ((ModPFormula.mod i (Γ ++ [ψ])).iff
      (((ModPFormula.mod i Γ).and ψ.neg).or ((ModPFormula.mod (i - 1) Γ).and ψ))).depth ∧
    6 ≤ ((ModPFormula.mod i (Γ ++ [ψ])).iff
      (((ModPFormula.mod i Γ).and ψ.neg).or ((ModPFormula.mod (i - 1) Γ).and ψ))).depth := by
  have h6 := six_le_depth_mod_iff_axiom i Γ ψ
  exact ⟨Nat.lt_of_lt_of_le (by decide) h6, h6⟩

private def dupVar0 (p : ℕ) : ℕ → ModPFormula p ℕ
  | 0 => .var 0
  | n + 1 => (dupVar0 p n).and (dupVar0 p n)

private lemma dupVar0_andSubdepth (p n : ℕ) : (dupVar0 p n).andSubdepth = 0 := by
  induction n with
  | zero => simp [dupVar0]
  | succ n ih => simp [dupVar0, ih]

private lemma dupVar0_depth_le (p n : ℕ) : (dupVar0 p n).depth ≤ 1 := by
  cases n with
  | zero => simp [dupVar0]
  | succ n => simp [dupVar0, dupVar0_andSubdepth]

private lemma pow_le_dupVar0_size (p n : ℕ) : 2 ^ n ≤ (dupVar0 p n).size := by
  induction n with
  | zero => simp [dupVar0]
  | succ n ih =>
    simp only [dupVar0, ModPFormula.size_and, pow_succ']
    omega

/-- Witness separating proof step count `π.steps` from syntactic proof size `π.size` and
subformula count (`arXiv:2301.10617v3`, Theorem 5.2, `main.tex:858, 862, 876`):
1. For every `k : ℕ`, there is a depth-`1` `demorganFrege` proof with `k + 1` steps and syntactic
   size at least `2 ^ k` (via repeated conjunction `A ↦ A ∧ A`).
2. For every `M : ℕ`, there is a depth-`3` `1`-step `demorganFrege` proof from empty hypotheses
   whose syntactic size and distinct subformula count are both at least `M` (via unbounded-arity
   `MOD_{p,0}`). -/
theorem errata_frege_steps_vs_size_unbounded (p : ℕ) :
    (∀ k : ℕ, ∃ π₁ : ModPFregeProof demorganFrege p {ModPFormula.var (0 : ℕ)} 1,
      π₁.steps = k + 1 ∧ 2 ^ k ≤ π₁.size) ∧
    (∀ M : ℕ, ∃ π₂ : ModPFregeProof demorganFrege p (∅ : Finset (ModPFormula p ℕ)) 3,
      let _ := Classical.decEq (ModPFormula p ℕ)
      π₂.steps = 1 ∧ M ≤ π₂.size ∧ M ≤ (subformulasList π₂.lines).dedup.length) := by
  constructor
  · intro k
    let lines : List (ModPFormula p ℕ) := (List.range (k + 1)).map (dupVar0 p)
    have hlines_len : lines.length = k + 1 := by simp [lines]
    let π₁ : ModPFregeProof demorganFrege p {ModPFormula.var (0 : ℕ)} 1 :=
      { lines := lines
        depth_le := fun φ hφ ↦ by
          obtain ⟨m, _, rfl⟩ := List.mem_map.mp hφ
          exact dupVar0_depth_le p m
        valid := fun j hj ↦ by
          have hj_lt : j < k + 1 := by simpa [lines] using hj
          simp only [lines, List.getElem_map, List.getElem_range]
          cases j with
          | zero => exact Or.inl (Finset.mem_singleton_self _)
          | succ m =>
            right; right
            have h21 : 21 < demorganFrege.rules.length := by decide
            refine ⟨demorganFrege.rules[21]'h21, List.getElem_mem h21,
              fun _ ↦ dupVar0 p m, rfl, fun s hs ↦ ?_⟩
            have hr21 : (demorganFrege.rules[21]'h21).premises = [DeMorganSchema.var 0] := rfl
            rw [hr21, List.mem_singleton] at hs
            subst hs
            refine ⟨m, Nat.lt_succ_self m, rfl⟩ }
    have hmemk : dupVar0 p k ∈ lines :=
      List.mem_map.mpr ⟨k, List.mem_range.mpr (Nat.lt_succ_self k), rfl⟩
    have hsz : 2 ^ k ≤ π₁.size := by
      rw [ModPFregeProof.size_def, ← ModPFormula.sizeList_eq_sum_map]
      exact (pow_le_dupVar0_size p k).trans (ModPFormula.mem_size_le_sizeList hmemk)
    exact ⟨π₁, hlines_len, hsz⟩
  · intro M
    let _ := Classical.decEq (ModPFormula p ℕ)
    let varsList : List (ModPFormula p ℕ) := (List.finRange M).map fun j : Fin M ↦ .var j.1
    let φ_M : ModPFormula p ℕ := .mod 0 varsList
    let ψ_M : ModPFormula p ℕ := φ_M.neg.or φ_M
    have hφ_dep : φ_M.depth ≤ 1 := by
      dsimp only [φ_M]
      rw [ModPFormula.depth_mod]
      refine Nat.succ_le_succ (ModPFormula.depthList_le_iff.mpr fun χ hχ ↦ ?_)
      obtain ⟨j, _, rfl⟩ := List.mem_map.mp hχ
      simp
    have hψ_dep : ψ_M.depth ≤ 3 := by
      have hφ_dep' : (ModPFormula.mod 0 varsList).depth ≤ 1 := hφ_dep
      dsimp only [ψ_M, φ_M]
      rw [ModPFormula.depth_or, ModPFormula.orSubdepth_neg, ModPFormula.orSubdepth_mod]
      omega
    let π₂ : ModPFregeProof demorganFrege p (∅ : Finset (ModPFormula p ℕ)) 3 :=
      { lines := [ψ_M]
        depth_le := fun φ hφ ↦ by rw [List.mem_singleton.mp hφ]; exact hψ_dep
        valid := fun j hj ↦ by
          simp only [List.length_singleton] at hj
          have hj0 : j = 0 := by omega
          subst hj0
          right; right
          have h10 : 10 < demorganFrege.rules.length := by decide
          refine ⟨demorganFrege.rules[10]'h10, List.getElem_mem h10,
            fun _ ↦ φ_M, rfl, fun s hs ↦ ?_⟩
          have hr10 : (demorganFrege.rules[10]'h10).premises = [] := rfl
          rw [hr10] at hs
          exact False.elim (List.not_mem_nil hs) }
    have hnodup : varsList.Nodup :=
      List.Nodup.map (fun a b h ↦ Fin.ext (ModPFormula.var.inj h)) (List.nodup_finRange M)
    have hmem_sub : ∀ χ ∈ varsList, χ ∈ (subformulasList π₂.lines).dedup := by
      intro χ hχ
      rw [List.mem_dedup]
      refine mem_subformulasList_of_mem (List.mem_singleton.mpr rfl) χ ?_
      refine mem_subformulas_or_right (a := φ_M.neg) (b := φ_M) ?_
      exact mem_subformulas_mod_of_mem hχ (mem_subformulas_self χ)
    have hsub_fin : varsList.toFinset ⊆ ((subformulasList π₂.lines).dedup).toFinset :=
      fun χ hχ ↦ List.mem_toFinset.mpr (hmem_sub χ (List.mem_toFinset.mp hχ))
    have hdedup_le : M ≤ (subformulasList π₂.lines).dedup.length := by
      calc M = varsList.length := by simp [varsList]
        _ = varsList.toFinset.card := (List.toFinset_card_of_nodup hnodup).symm
        _ ≤ ((subformulasList π₂.lines).dedup).toFinset.card := Finset.card_le_card hsub_fin
        _ ≤ (subformulasList π₂.lines).dedup.length := List.toFinset_card_le _
    have hsz_le : M ≤ π₂.size := by
      rw [ModPFregeProof.size_def, ← ModPFormula.sizeList_eq_sum_map]
      exact hdedup_le.trans
        ((List.Sublist.length_le (List.dedup_sublist _)).trans (length_subformulasList_le _))
    exact ⟨π₂, rfl, hsz_le, hdedup_le⟩

end PHPEquivalenceAndErrata

end Papers.arxiv_2301_10617
