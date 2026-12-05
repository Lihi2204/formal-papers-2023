module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Geir Agnarsson, Elie Alhajjar, and
Aleyah Dawkins, "On locally finite ordered rooted trees and their rooted subtrees",
arXiv:2312.11379 (v1), https://arxiv.org/abs/2312.11379v1. Original paper copyright (c) 2023
the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import Mathlib.Data.List.TFAE
public import Papers.arxiv_2312_11379.MockInverse
public import Papers.arxiv_2312_11379.SubthresholdTrees
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Well-Behaved Ratio Tightness Counterexamples and Sharp Characterization

Counterexamples and the sharp three-way equivalence (`List.TFAE`) for well-behaved sequences with
ratio limit $\alpha = 0$ from Section 3.1 of Agnarsson, Alhajjar, and Dawkins
(`arXiv:2312.11379v1`), proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2312_11379.strictMonoOn_sq_factorial_Ici_one`,
  `Papers.arxiv_2312_11379.isWellBehavedWith_sq_factorial`
- `Papers.arxiv_2312_11379.not_exists_nat_factorial_prod_sq_factorial`,
  `Papers.arxiv_2312_11379.not_exists_tendsto_atTop_factorial_prod_factorial`,
  `Papers.arxiv_2312_11379.asymptoticallyEquivalentInfinitelyOften_realize_factorial`
- `Papers.arxiv_2312_11379.tfae_isWellBehavedWith_zero`

## Source correspondence

Corresponds to `arxiv_ver1.tex` (`arXiv:2312.11379v1`), Section 3.1:
- `\label{obs:f-iff}` (lines 1426–1443): `isWellBehavedWith_sq_factorial`,
  `not_exists_nat_factorial_prod_sq_factorial`, `not_exists_tendsto_atTop_factorial_prod_factorial`,
  `asymptoticallyEquivalentInfinitelyOften_realize_factorial`, `tfae_isWellBehavedWith_zero`.

## Formalization Notes

`arxiv_ver1.tex`, `\label{obs:f-iff}` (lines 1436–1443): (a) requiring $p : \mathbb{N} \to
\mathbb{N}_0$ and omitting $f(1)$ in $f(n) = f(1)(n - 1)! \prod_{j=1}^{n-1} p(j)$ fails even
when $\alpha = 0$ and $f(1) = 1$, e.g. at $f(n) = (n!)^2$
(`not_exists_nat_factorial_prod_sq_factorial`); and (b) equating bound-ratio tightness from
`\label{obs:easy-s-bounds}` with $s(\mathbf{T}_h) \sim h^{\lambda_h}$ infinitely often fails
at $f(n) = n!$ ($\alpha = 1$), where `realizeLFORITree` satisfies $s(\mathbf{T}_h) \sim
h^{\lambda_h}$ along $h_k = (k + 3)! - 1$
(`asymptoticallyEquivalentInfinitelyOften_realize_factorial`) with no diverging factor sequence
(`not_exists_tendsto_atTop_factorial_prod_factorial`); see `tfae_isWellBehavedWith_zero`.
-/

public section

namespace Papers.arxiv_2312_11379

open Asymptotics Filter Real Set SimpleGraph
open scoped Topology

/-! ### Counterexamples and Sharp Repaired Characterization for Well-Behaved Sequences -/

private lemma factorial_prod_succ_eq {p : ℕ → ℝ} {c : ℝ} {n : ℕ} (hn : 1 ≤ n) :
    c * (n.factorial : ℝ) * (∏ j ∈ Finset.Icc 1 n, p j) =
      (n : ℝ) * (c * ((n - 1).factorial : ℝ) * ∏ j ∈ Finset.Icc 1 (n - 1), p j) * p n := by
  rcases n with _ | m; · omega
  have hIcc : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
    ext j; simp only [Finset.mem_insert, Finset.mem_Icc]; omega
  have hnot : m + 1 ∉ Finset.Icc 1 m := by simp only [Finset.mem_Icc]; omega
  rw [Nat.add_sub_cancel, hIcc, Finset.prod_insert hnot, Nat.factorial_succ]; push_cast; ring

private lemma ennreal_ratio_eq_ofReal {f : ℕ → ℕ} {i : ℕ} (hf1 : 1 ≤ f (i + 1)) :
    ((i * f i : ℕ) : ENNReal) / (f (i + 1) : ENNReal) =
      ENNReal.ofReal ((i : ℝ) * (f i : ℝ) / (f (i + 1) : ℝ)) := by
  rw [ENNReal.ofReal_div_of_pos (Nat.cast_pos.mpr hf1), ← Nat.cast_mul, ENNReal.ofReal_natCast,
    ENNReal.ofReal_natCast]

/-- The sequence $n \mapsto (n!)^2$ is strictly increasing on $\{1, 2, \dots\}$. -/
theorem strictMonoOn_sq_factorial_Ici_one :
    StrictMonoOn (fun n : ℕ ↦ (n.factorial) ^ 2) (Ici 1) := fun _ ha _ _ hab ↦
  Nat.pow_lt_pow_left (strictMonoOn_factorial_Ici_one ha (mem_Ici.mpr (by omega)) hab) (by omega)

/-- The sequence $n \mapsto (n!)^2$ is well-behaved with ratio limit $\alpha = 0$. -/
theorem isWellBehavedWith_sq_factorial : IsWellBehavedWith (fun n : ℕ ↦ (n.factorial) ^ 2) 0 := by
  refine ⟨fun i _ ↦ Nat.pow_pos (Nat.factorial_pos i), ?_⟩
  have hzero : Tendsto (fun i : ℕ ↦ (i : ℝ) / ((i : ℝ) + 1) ^ 2) atTop (𝓝 0) :=
    squeeze_zero' ((eventually_ge_atTop 1).mono fun _ _ ↦ by positivity)
      ((eventually_ge_atTop 1).mono fun i _ ↦ by
        have hi1 : (0 : ℝ) < (i : ℝ) + 1 := by positivity
        rw [Function.comp_def, div_le_iff₀ (pow_pos hi1 2), sq, ← mul_assoc,
          inv_mul_cancel₀ hi1.ne', one_mul]; linarith)
      (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
  have h0_enn : Tendsto (fun i : ℕ ↦ ENNReal.ofReal ((i : ℝ) / ((i : ℝ) + 1) ^ 2)) atTop (𝓝 0) :=
    by simpa [ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal hzero
  refine h0_enn.congr' ((eventually_ge_atTop 1).mono fun i _ ↦ ?_)
  dsimp only; rw [ennreal_ratio_eq_ofReal (f := fun n : ℕ ↦ (n.factorial) ^ 2)
    (Nat.pow_pos (Nat.factorial_pos _))]
  congr 1; rw [Nat.factorial_succ]; push_cast
  have hfac : (i.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero i)
  have hi1 : (i : ℝ) + 1 ≠ 0 := by positivity
  field_simp [hfac, hi1]

/-- Counterexample: although $f(n) = (n!)^2$ satisfies $f(1) = 1$, is strictly increasing on
$\{1, 2, \dots\}$, and is well-behaved with $\alpha = 0$, there is no integer-valued sequence
$p : \mathbb{N} \to \mathbb{N}$ such that $f(n) = (n - 1)! \prod_{j=1}^{n-1} p(j)$ for all
$n \ge 1$. -/
theorem not_exists_nat_factorial_prod_sq_factorial :
    ¬ ∃ p : ℕ → ℕ, ∀ n ≥ 1,
      (n.factorial) ^ 2 = (n - 1).factorial * ∏ j ∈ Finset.Icc 1 (n - 1), p j := by
  rintro ⟨p, hp⟩; have h2 := hp 2 (by omega); have h3 := hp 3 (by omega)
  rw [show Finset.Icc 1 (2 - 1) = {1} by decide, Finset.prod_singleton] at h2
  rw [show Finset.Icc 1 (3 - 1) = {1, 2} by decide, Finset.prod_pair (by decide)] at h3
  change 4 = 1 * p 1 at h2; change 36 = 2 * (p 1 * p 2) at h3
  rw [one_mul] at h2; rw [← h2] at h3; omega

/-- No diverging real sequence $p : \mathbb{N} \to \mathbb{R}$ represents $n!$ as
$(n - 1)! \prod_{j=1}^{n-1} p(j)$ for all $n \ge 1$. -/
theorem not_exists_tendsto_atTop_factorial_prod_factorial :
    ¬ ∃ p : ℕ → ℝ, Tendsto p atTop atTop ∧
      ∀ n ≥ 1, (n.factorial : ℝ) = ((n - 1).factorial : ℝ) * ∏ j ∈ Finset.Icc 1 (n - 1), p j := by
  rintro ⟨p, hp_top, hp_eq⟩
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hp_top.eventually_gt_atTop 2)
  let n := max 1 N; have hn : 1 ≤ n := le_max_left 1 N
  have h1 := hp_eq n hn; have h2 := hp_eq (n + 1) (by omega)
  rw [Nat.add_sub_cancel, ← one_mul (n.factorial : ℝ), factorial_prod_succ_eq hn, one_mul,
    ← h1, Nat.factorial_succ, Nat.cast_mul] at h2
  have hfac : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hpn : (n : ℝ) * p n = (n : ℝ) + 1 := mul_right_cancel₀ hfac (by push_cast at h2; linarith)
  nlinarith [Nat.one_le_cast (α := ℝ).mpr hn, hN n (le_max_right 1 N)]

private lemma ancestor_mem_of_parent_mem {V : Type*} (S : ORTree V) {A : Set V}
    (hroot : S.root ∈ A) (hpar : ∀ v ∈ A, v ≠ S.root → S.parent v ∈ A) :
    ∀ v ∈ A, ∀ w, S.IsAncestor w v → w ∈ A := by
  intro v hv w hw; induction hd : S.level v generalizing v with
  | zero => exact (S.isAncestor_root_iff.mp ((S.level_eq_zero_iff.mp hd) ▸ hw)).symm ▸ hroot
  | succ d ih =>
    rcases eq_or_ne w v with rfl | hne; · exact hv
    have hvr : v ≠ S.root := fun hr ↦ by rw [hr, S.level_root] at hd; omega
    have hlev := (S.isChild_parent hvr).level_eq
    exact ih (S.parent v) (hpar v hv hvr)
      ((S.isAncestor_iff_eq_or_isAncestor_parent hvr).mp hw |>.resolve_left hne) (by omega)

private lemma one_sub_sum_le_prod {ι : Type*} (s : Finset ι) {x y : ι → ℝ}
    (hx0 : ∀ i ∈ s, 0 ≤ x i) (hy0 : ∀ i ∈ s, 0 ≤ y i) (hxy : ∀ i ∈ s, 1 - x i ≤ y i) :
    1 - ∑ i ∈ s, x i ≤ ∏ i ∈ s, y i := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha]
    have hS : 0 ≤ ∑ i ∈ s, x i := Finset.sum_nonneg fun i hi ↦ hx0 i (Finset.mem_insert_of_mem hi)
    have hP : 0 ≤ ∏ i ∈ s, y i := Finset.prod_nonneg fun i hi ↦ hy0 i (Finset.mem_insert_of_mem hi)
    have hya := hy0 a (Finset.mem_insert_self a s); have hxa := hx0 a (Finset.mem_insert_self a s)
    have hle := hxy a (Finset.mem_insert_self a s)
    have ih' := ih (fun i hi ↦ hx0 i (Finset.mem_insert_of_mem hi))
      (fun i hi ↦ hy0 i (Finset.mem_insert_of_mem hi))
      (fun i hi ↦ hxy i (Finset.mem_insert_of_mem hi))
    by_cases hx1 : x a ≤ 1
    · nlinarith [mul_le_mul_of_nonneg_left ih' (sub_nonneg.mpr hx1),
        mul_le_mul_of_nonneg_right hle hP]
    · nlinarith [mul_nonneg hya hP]

private lemma realize_factorial_subtreeCount_lower (k : ℕ) :
    let L : ℕ → ℕ := mockInverse Nat.factorial
    let hL0 : L 0 = 1 := mockInverse_zero strictMonoOn_factorial_Ici_one
    let hLmono : Monotone L := monotone_mockInverse strictMonoOn_factorial_Ici_one
    (∏ c : Fin (k + 2), ((k + 3).factorial -
      (if c.1 = 0 then (k + 2).factorial else (c.1 + 1).factorial) + 1)) ≤
    ((realizeLFORITree L hL0 hLmono).trunc ((k + 3).factorial - 1)).subtreeCount := by
  classical
  intro L hL0 hLmono; let T := realizeLFORITree L hL0 hLmono
  have hT := isLFORITree_realizeLFORITree L hL0 hLmono
  let V := {p : ℕ × ℕ // p.2 < L p.1}; let h := (k + 3).factorial - 1
  let start : ℕ → ℕ := fun c ↦ if c = 0 then (k + 2).factorial else (c + 1).factorial
  let Dom := ∀ c : Fin (k + 2), Fin ((k + 3).factorial - start c.1 + 1)
  let lim (g : Dom) (c : ℕ) : ℕ := start c + if hc : c < k + 2 then (g ⟨c, hc⟩).1 else 0
  have hlt_fac := strictMonoOn_factorial_Ici_one (mem_Ici.mpr (by omega : 1 ≤ k + 2))
    (mem_Ici.mpr (by omega : 1 ≤ k + 3)) (by omega)
  have hLh_eq : L h = k + 2 := mockInverse_eq_of_mem_Ico strictMonoOn_factorial_Ici_one
    (by omega) (by dsimp only [h]; omega) (Nat.sub_lt (Nat.factorial_pos _) zero_lt_one)
  let buildSet (g : Dom) : Set {v : V // T.level v ≤ h} := {v | v.1.1.1 < lim g v.1.1.2}
  have hroot : ∀ g : Dom, (T.trunc h).root ∈ buildSet g := fun g ↦ by
    change ((T.trunc h).root : V).1.1 < lim g ((T.trunc h).root : V).1.2
    rw [ORTree.trunc_root_val]; dsimp only [T]; rw [root_realizeLFORITree, realizeRoot_val]
    dsimp only [lim, start]; simp only [↓reduceIte]
    have := Nat.factorial_pos (k + 2); omega
  have hpar : ∀ (g : Dom) (v : {v : V // T.level v ≤ h}), v ∈ buildSet g →
      v ≠ (T.trunc h).root → (T.trunc h).parent v ∈ buildSet g := fun g v hv hv_ne ↦ by
    have hc := (T.trunc h).isChild_parent hv_ne
    rw [ORTree.trunc_isChild_iff, isChild_realizeLFORITree_iff] at hc
    change ((T.trunc h).parent v).1.1.1 < lim g ((T.trunc h).parent v).1.1.2; rw [hc.2]
    rcases v with ⟨⟨⟨_ | d, c⟩, hcL⟩, hvh⟩
    · exfalso; apply hc.1; apply Subtype.ext; rw [realizeRoot_val]
      change c < L 0 at hcL; rw [hL0] at hcL; apply Prod.ext; · rfl
      · dsimp only; omega
    · change d + 1 < lim g c at hv; rw [realizeParent_succ_val]; dsimp only
      split_ifs with hlt_c; · omega
      · have hc_lt : c < k + 2 := hcL.trans_le
          (hLh_eq ▸ hLmono ((level_realizeLFORITree L hL0 hLmono _).symm.trans_le hvh))
        have hd_lt : d < (k + 2).factorial := by
          by_contra hge; push Not at hge
          have hLd : k + 2 ≤ L d :=
            (mockInverse_apply_self strictMonoOn_factorial_Ici_one (by omega : 1 ≤ k + 2)) ▸
              hLmono hge
          omega
        dsimp only [lim, start]; simp only [↓reduceIte]; omega
  let φ : Dom → (T.trunc h).rootedSubtrees := fun g ↦ (T.trunc h).rootedSubtreesEquiv.symm
    ⟨buildSet g, hroot g, ancestor_mem_of_parent_mem (T.trunc h) (hroot g) (hpar g)⟩
  have hφ_inj : Function.Injective φ := fun g₁ g₂ heq ↦ funext fun ⟨c, hc⟩ ↦ Fin.ext <| by
    have hset : buildSet g₁ = buildSet g₂ :=
      congrArg Subtype.val ((Equiv.symm_apply_eq (T.trunc h).rootedSubtreesEquiv).mp heq)
    have hstart_le : start c ≤ (k + 2).factorial := by
      dsimp only [start]; split_ifs; · exact le_rfl
      · exact Nat.factorial_le (by omega)
    have hmem : ∀ (g : Dom) (r : ℕ) (_ : r < (k + 3).factorial - start c),
        (⟨⟨(start c + r, c), by
          dsimp only [start]; split_ifs
          · have := hL0 ▸ hLmono (Nat.zero_le ((k + 2).factorial + r)); omega
          · have hs : L (c + 1).factorial = c + 1 :=
              mockInverse_apply_self strictMonoOn_factorial_Ici_one (by omega : 1 ≤ c + 1)
            have hm := hLmono (Nat.le_add_right (c + 1).factorial r); omega⟩,
          by rw [level_realizeLFORITree]; dsimp only [h]; omega⟩ :
          {v : V // T.level v ≤ h}) ∈ buildSet g ↔ r < (g ⟨c, hc⟩).1 := fun g r _ ↦ by
      change start c + r < lim g c ↔ r < (g ⟨c, hc⟩).1
      dsimp only [lim]; rw [dite_eq_left hc]; omega
    have habs : ∀ q₁ q₂ : Dom, buildSet q₁ = buildSet q₂ → (q₁ ⟨c, hc⟩).1 < (q₂ ⟨c, hc⟩).1 →
        False := fun q₁ q₂ hqs hlt ↦ by
      have hr : (q₁ ⟨c, hc⟩).1 < (k + 3).factorial - start c := by
        have hq2 := (q₂ ⟨c, hc⟩).2; dsimp only at hq2; omega
      exact lt_irrefl _
        ((hmem q₁ (q₁ ⟨c, hc⟩).1 hr).mp (hqs ▸ (hmem q₂ (q₁ ⟨c, hc⟩).1 hr).mpr hlt))
    by_contra hne; rcases lt_or_gt_of_ne hne with h | h
    · exact habs g₁ g₂ hset h
    · exact habs g₂ g₁ hset.symm h
  have : Finite {v : V // T.level v ≤ h} := hT.1.finite_level_le h
  have hcard : Nat.card Dom = ∏ c : Fin (k + 2), ((k + 3).factorial - start c.1 + 1) := by
    rw [Nat.card_pi]; simp_rw [Nat.card_fin]
  rw [← hcard, ORTree.subtreeCount_def]; exact Nat.card_le_card_of_injective φ hφ_inj

/-- Counterexample to the reverse direction of bound-ratio tightness vs subtree-count equivalence:
for the threshold function $f(n) = n!$ ($\alpha = 1 \ne 0$), the spine-attached LFOR-`i`-tree
`realizeLFORITree (mockInverse Nat.factorial)` still satisfies $s(T_h) \sim h^{\lambda(T_h)}$
along $h_k = (k + 3)! - 1$. -/
theorem asymptoticallyEquivalentInfinitelyOften_realize_factorial :
    let L : ℕ → ℕ := mockInverse Nat.factorial
    let hL0 : L 0 = 1 := mockInverse_zero strictMonoOn_factorial_Ici_one
    let hLmono : Monotone L := monotone_mockInverse strictMonoOn_factorial_Ici_one
    let T := realizeLFORITree L hL0 hLmono
    AsymptoticallyEquivalentInfinitelyOften (fun h ↦ ((T.trunc h).subtreeCount : ℝ))
      (fun h ↦ (h : ℝ) ^ (T.trunc h).leafCount) := by
  intro L hL0 hLmono T; have hT := isLFORITree_realizeLFORITree L hL0 hLmono
  rw [asymptoticallyEquivalentInfinitelyOften_iff]
  refine ⟨fun k ↦ (k + 3).factorial - 1, fun k₁ k₂ hlt ↦ ?_, ?_⟩
  · have := strictMonoOn_factorial_Ici_one (mem_Ici.mpr (by omega : 1 ≤ k₁ + 3))
      (mem_Ici.mpr (by omega : 1 ≤ k₂ + 3)) (by omega)
    have := Nat.factorial_pos (k₁ + 3); dsimp only; omega
  · have hlam : ∀ k : ℕ, (T.trunc ((k + 3).factorial - 1)).leafCount = k + 2 := fun k ↦ by
      rw [trunc_realizeLFORITree_leafCount]
      have := strictMonoOn_factorial_Ici_one (mem_Ici.mpr (by omega : 1 ≤ k + 2))
        (mem_Ici.mpr (by omega : 1 ≤ k + 3)) (by omega)
      exact mockInverse_eq_of_mem_Ico strictMonoOn_factorial_Ici_one (by omega) (by omega)
        (Nat.sub_lt (Nat.factorial_pos _) zero_lt_one)
    have hlo_lim : Tendsto (fun k : ℕ ↦ 1 - 3 / ((k : ℝ) + 3)) atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
        ((tendsto_const_nhds (x := (3 : ℝ))).div_atTop
          (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (3 : ℝ)))))
    have hs_div_fac : Tendsto (fun k : ℕ ↦ ((T.trunc ((k + 3).factorial - 1)).subtreeCount : ℝ) /
        (((k + 3).factorial : ℝ) ^ (k + 2))) atTop (𝓝 1) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo_lim tendsto_const_nhds
        (Eventually.of_forall fun k ↦ ?_) (Eventually.of_forall fun k ↦ ?_)
      · let start (c : Fin (k + 2)) : ℕ :=
          if c.1 = 0 then (k + 2).factorial else (c.1 + 1).factorial
        have hfac_pos : (0 : ℝ) < ((k + 3).factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
        have hstart_le : ∀ c : Fin (k + 2), start c ≤ (k + 3).factorial := fun c ↦ by
          dsimp only [start]; split_ifs <;> exact Nat.factorial_le (by omega)
        have hsum_nat : ∑ c : Fin (k + 2), start c ≤ 3 * (k + 2).factorial := by
          have hpt : ∀ c : Fin (k + 2), start c ≤
              (if c = ⟨0, by omega⟩ then (k + 2).factorial else 0) +
              (if c = ⟨k + 1, by omega⟩ then (k + 2).factorial else 0) + (k + 1).factorial := by
            intro c; dsimp only [start]
            by_cases hc0 : c = ⟨0, by omega⟩; · subst hc0; simp
            by_cases hck : c = ⟨k + 1, by omega⟩; · subst hck; simp
            · simp only [hc0, hck, show c.1 ≠ 0 from fun h ↦ hc0 (Fin.ext h), ↓reduceIte, zero_add]
              have : c.1 ≠ k + 1 := fun h ↦ hck (Fin.ext h); exact Nat.factorial_le (by omega)
          have hsum := Finset.sum_le_sum fun c (_ : c ∈ Finset.univ) ↦ hpt c
          simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
            Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hsum
          nlinarith [Nat.factorial_succ (k + 1)]
        have hsum_div : ∑ c : Fin (k + 2), (start c : ℝ) / ((k + 3).factorial : ℝ) ≤
            3 / ((k : ℝ) + 3) := by
          simp_rw [div_eq_mul_inv, ← Finset.sum_mul, ← div_eq_mul_inv]
          rw [div_le_div_iff₀ hfac_pos (by positivity)]
          have hsr : (∑ c : Fin (k + 2), (start c : ℝ)) ≤ 3 * ((k + 2).factorial : ℝ) := by
            exact_mod_cast hsum_nat
          have hfe : ((k + 3).factorial : ℝ) = ((k : ℝ) + 3) * ((k + 2).factorial : ℝ) := by
            rw [Nat.factorial_succ]; push_cast; ring
          rw [hfe]; nlinarith [Nat.cast_nonneg (α := ℝ) k]
        have hprod_lo := one_sub_sum_le_prod Finset.univ
          (x := fun c : Fin (k + 2) ↦ (start c : ℝ) / ((k + 3).factorial : ℝ))
          (y := fun c : Fin (k + 2) ↦
            (((k + 3).factorial - start c + 1 : ℕ) : ℝ) / ((k + 3).factorial : ℝ))
          (fun _ _ ↦ by positivity) (fun _ _ ↦ by positivity) fun c _ ↦ by
            rw [le_div_iff₀ hfac_pos, sub_mul, one_mul, div_mul_cancel₀ _ hfac_pos.ne',
              Nat.cast_add, Nat.cast_sub (hstart_le c), Nat.cast_one]; linarith
        have hprod_div : (∏ c : Fin (k + 2), ((((k + 3).factorial - start c + 1 : ℕ) : ℝ) /
            ((k + 3).factorial : ℝ))) ≤ ((T.trunc ((k + 3).factorial - 1)).subtreeCount : ℝ) /
              ((k + 3).factorial : ℝ) ^ (k + 2) := by
          rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
          exact div_le_div_of_nonneg_right
            (by simpa only [Nat.cast_prod] using
              (Nat.cast_le (α := ℝ)).mpr (realize_factorial_subtreeCount_lower k)) (by positivity)
        linarith
      · have hb := hT.subtreeCount_le_pow_trunc_leafCount ((k + 3).factorial - 1)
        rw [hlam k, show (k + 3).factorial - 1 + 1 = (k + 3).factorial by
          have := Nat.factorial_pos (k + 3); omega] at hb
        exact (div_le_one (by positivity)).mpr (by exact_mod_cast hb)
    have h1_mul : Tendsto (fun i : ℕ ↦ (i : ℝ) * (1 / ((i + 1).factorial : ℝ))) atTop (𝓝 0) :=
      squeeze_zero' ((eventually_ge_atTop 1).mono fun _ _ ↦ by positivity)
        ((eventually_ge_atTop 1).mono fun i _ ↦ by
          have hbd : i * (i + 1) ≤ (i + 1).factorial := by
            rw [Nat.factorial_succ]; nlinarith [Nat.self_le_factorial i]
          rw [mul_one_div, div_le_div_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos _)) (by positivity)]
          have : ((i * (i + 1) : ℕ) : ℝ) ≤ ((i + 1).factorial : ℝ) := Nat.cast_le.mpr hbd
          push_cast at this; linarith)
        ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop
          (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (1 : ℝ)))))
    have hh_div_fac := (tendsto_pred_pow_div_pow_one
      (Eventually.of_forall fun i ↦ Nat.factorial_pos (i + 1)) h1_mul).comp
        (tendsto_add_atTop_nat 2)
    have hquot := hs_div_fac.div hh_div_fac one_ne_zero; rw [div_one] at hquot
    refine hquot.congr' (Eventually.of_forall fun k ↦ ?_)
    dsimp only [Pi.div_apply, Function.comp_def]
    have hfac_pos : (0 : ℝ) < ((k + 3).factorial : ℝ) ^ (k + 2) := by positivity
    rw [hlam k]; exact div_div_div_cancel_right₀ hfac_pos.ne' _ _

/-- Sharp repaired three-way characterization for a well-behaved sequence $f : \mathbb{N} \to
\mathbb{N}$ strictly increasing on $\{1, 2, \dots\}$: $\alpha = 0$ is equivalent to asymptotic
tightness of the natural lower-to-upper bound ratio along infinitely many pairs $k_m \le h_m$, and
to a positive real factorial-product representation $f(n) = f(1) (n - 1)! \prod_{j=1}^{n-1} p(j)$
with $p(j) \to +\infty$. -/
theorem tfae_isWellBehavedWith_zero {f : ℕ → ℕ} (hf_mono : StrictMonoOn f (Ici 1))
    (hwb : IsWellBehaved f) :
    List.TFAE
      [ IsWellBehavedWith f 0,
        ∃ h k : ℕ → ℕ, StrictMono h ∧ (∀ m : ℕ, k m ≤ h m) ∧
          Tendsto (fun m : ℕ ↦ (((h m - k m + 1 : ℕ) ^ mockInverse f (k m) : ℕ) : ℝ) /
            (((h m + 1 : ℕ) ^ mockInverse f (h m) : ℕ) : ℝ)) atTop (𝓝 1),
        ∃ p : ℕ → ℝ, (∀ j ≥ 1, 0 < p j) ∧ Tendsto p atTop atTop ∧
          ∀ n ≥ 1, (f n : ℝ) = (f 1 : ℝ) * ((n - 1).factorial : ℝ) *
            ∏ j ∈ Finset.Icc 1 (n - 1), p j ] := by
  have hfpos : ∀ i ≥ 1, 1 ≤ f i := let ⟨_, h⟩ := hwb; h.1
  tfae_have 1 → 2 := fun ⟨_, htend⟩ ↦ by
    have h0 := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp htend
    rw [ENNReal.toReal_zero] at h0
    have hmul : Tendsto (fun i : ℕ ↦ (i : ℝ) * ((f i : ℝ) / (f (i + 1) : ℝ))) atTop (𝓝 0) :=
      h0.congr' ((eventually_ge_atTop 1).mono fun i _ ↦ by
        dsimp only [Function.comp_def]
        rw [ENNReal.toReal_div, ENNReal.toReal_natCast, ENNReal.toReal_natCast, Nat.cast_mul,
          mul_div_assoc])
    have hfi_lt : ∀ i ≥ 1, f i < f (i + 1) := fun i hi ↦
      hf_mono hi (mem_Ici.mpr (by omega)) (by omega)
    have hstep : ∀ j : ℕ, f (j + 1) < f (j + 2) := fun j ↦
      hf_mono (mem_Ici.mpr (by omega)) (mem_Ici.mpr (by omega)) (by omega)
    refine ⟨fun j ↦ f (j + 2) - 1, fun j ↦ f (j + 1), fun j₁ j₂ hlt ↦ ?_,
      fun j ↦ by have := hstep j; dsimp only; omega, ?_⟩
    · have h1 := hf_mono self_mem_Ici (mem_Ici.mpr (by omega : 1 ≤ j₁ + 2)) (by omega)
      have h2 := hf_mono (mem_Ici.mpr (by omega : 1 ≤ j₁ + 2))
        (mem_Ici.mpr (by omega : 1 ≤ j₂ + 2)) (by omega)
      dsimp only; omega
    · have hpow := tendsto_one_sub_pow_of_tendsto_mul_zero
        ((eventually_ge_atTop 1).mono fun _ _ ↦ by positivity)
        ((eventually_ge_atTop 1).mono fun i hi ↦
          (div_le_one (Nat.cast_pos.mpr (Nat.zero_lt_of_lt (hfi_lt i hi)))).mpr
            (Nat.cast_le.mpr (hfi_lt i hi).le)) hmul
      refine (hpow.comp (tendsto_add_atTop_nat 1)).congr' (Eventually.of_forall fun j ↦ ?_)
      have hlt : f (j + 1) < f (j + 2) := hstep j
      have hf2_pos : (0 : ℝ) < (f (j + 2) : ℝ) := Nat.cast_pos.mpr (by omega)
      have hh_lam : mockInverse f (f (j + 2) - 1) = j + 1 :=
        mockInverse_eq_of_mem_Ico hf_mono (i := j + 1) (by omega) (by omega)
          (by change f (j + 2) - 1 < f (j + 2); omega)
      dsimp only [Function.comp_def]
      rw [mockInverse_apply_self hf_mono (by omega : 1 ≤ j + 1), hh_lam,
        show f (j + 2) - 1 - f (j + 1) + 1 = f (j + 2) - f (j + 1) by omega,
        show f (j + 2) - 1 + 1 = f (j + 2) by omega, Nat.cast_pow, Nat.cast_pow,
        Nat.cast_sub hlt.le, ← div_pow, sub_div, div_self hf2_pos.ne']
  tfae_have 2 → 1 := by
    rintro ⟨h, k, hh_mono, hkh, hlim⟩; rcases hwb with ⟨α, _, hα_tend⟩
    by_cases hα0 : α = 0; · exact hα0 ▸ ⟨hfpos, hα_tend⟩
    · exfalso
      obtain ⟨δ, _, hδ_pos_e, hδ_lt⟩ := ENNReal.lt_iff_exists_real_btwn.mp (pos_iff_ne_zero.mpr hα0)
      have hδ_pos : 0 < δ := ENNReal.ofReal_pos.mp hδ_pos_e
      obtain ⟨I₀, hI₀⟩ := eventually_atTop.mp (hα_tend.eventually (lt_mem_nhds hδ_lt))
      let I : ℕ := max 2 I₀; have hI2 : 2 ≤ I := le_max_left 2 I₀
      have hratio_ev : ∀ᶠ m : ℕ in atTop,
          (((h m - k m + 1 : ℕ) ^ mockInverse f (k m) : ℕ) : ℝ) /
            (((h m + 1 : ℕ) ^ mockInverse f (h m) : ℕ) : ℝ) ≤ max (1 / 2) (Real.exp (-δ)) := by
        filter_upwards [hh_mono.tendsto_atTop.eventually_ge_atTop (f I),
          hh_mono.tendsto_atTop.eventually_ge_atTop 1] with m hmI hm1
        let i := mockInverse f (h m)
        have hi_ge : I ≤ i := (mockInverse_apply_self hf_mono (by omega : 1 ≤ I)) ▸
          monotone_mockInverse hf_mono hmI
        have hf1_le : f 1 ≤ h m :=
          (hf_mono.monotoneOn self_mem_Ici (mem_Ici.mpr (by omega)) (by omega)).trans hmI
        have hlt_fi1 : h m < f (i + 1) :=
          lt_apply_mockInverse_add_one (tendsto_atTop_of_strictMonoOn_Ici hf_mono) hf1_le
        have hh_pos : (0 : ℝ) < ((h m + 1 : ℕ) : ℝ) := by positivity
        by_cases hkm : k m < f i
        · have hlam_le : mockInverse f (k m) ≤ i - 1 := by
            by_cases hk1 : k m < f 1; · rw [mockInverse_of_lt_one hk1]; omega
            · push Not at hk1
              have hfk := apply_mockInverse_le (tendsto_atTop_of_strictMonoOn_Ici hf_mono) hk1
              by_contra hgt; push Not at hgt
              have := hf_mono.monotoneOn (mem_Ici.mpr (by omega : 1 ≤ i))
                (mem_Ici.mpr (one_le_mockInverse (bddAbove_of_strictMonoOn_Ici hf_mono (k m))))
                (by omega : i ≤ mockInverse f (k m)); omega
          have hpow1 : (((h m - k m + 1 : ℕ) ^ mockInverse f (k m) : ℕ) : ℝ) ≤
              ((h m + 1 : ℕ) : ℝ) ^ (i - 1) := by
            rw [Nat.cast_pow]
            exact (pow_le_pow_left₀ (by positivity)
              (Nat.cast_le.mpr (by omega : h m - k m + 1 ≤ h m + 1)) _).trans
              (pow_le_pow_right₀ (Nat.one_le_cast.mpr (by omega)) hlam_le)
          have hden_eq : (((h m + 1 : ℕ) ^ i : ℕ) : ℝ) =
              ((h m + 1 : ℕ) : ℝ) ^ (i - 1) * ((h m + 1 : ℕ) : ℝ) := by
            rw [Nat.cast_pow, ← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ i)]
          have hp : ((h m + 1 : ℕ) : ℝ) ^ (i - 1) ≠ 0 := by positivity
          calc (((h m - k m + 1 : ℕ) ^ mockInverse f (k m) : ℕ) : ℝ) / (((h m + 1 : ℕ) ^ i : ℕ) : ℝ)
              ≤ 1 / ((h m + 1 : ℕ) : ℝ) :=
                (div_le_div_of_nonneg_right hpow1 (by positivity)).trans_eq
                  (by rw [hden_eq, div_mul_eq_div_div, div_self hp])
            _ ≤ 1 / 2 := div_le_div_of_nonneg_left zero_le_one (by positivity)
                (by exact_mod_cast (by omega : 2 ≤ h m + 1))
            _ ≤ max (1 / 2) (Real.exp (-δ)) := le_max_left _ _
        · push Not at hkm
          rw [mockInverse_eq_of_mem_Ico hf_mono (by omega) hkm ((hkh m).trans_lt hlt_fi1)]
          have hbase : (((h m - k m + 1 : ℕ) : ℝ) / ((h m + 1 : ℕ) : ℝ)) ≤
              1 - (f i : ℝ) / (f (i + 1) : ℝ) := by
            have hsub : ((h m - k m + 1 : ℕ) : ℝ) = ((h m + 1 : ℕ) : ℝ) - (k m : ℝ) := by
              rw [Nat.cast_add, Nat.cast_sub (hkh m), Nat.cast_add]; ring
            have h1 : (((h m - k m + 1 : ℕ) : ℝ) / ((h m + 1 : ℕ) : ℝ)) ≤
                1 - (f i : ℝ) / ((h m + 1 : ℕ) : ℝ) := by
              rw [hsub, sub_div, div_self hh_pos.ne']
              linarith [div_le_div_of_nonneg_right (Nat.cast_le.mpr hkm) hh_pos.le]
            exact h1.trans (sub_le_sub_left (div_le_div_of_nonneg_left (Nat.cast_nonneg (f i))
              hh_pos (Nat.cast_le.mpr (by omega : h m + 1 ≤ f (i + 1)))) 1)
          have hexp1 : 1 - (f i : ℝ) / (f (i + 1) : ℝ) ≤
              Real.exp (-((f i : ℝ) / (f (i + 1) : ℝ))) := by
            linarith [add_one_le_exp (-((f i : ℝ) / (f (i + 1) : ℝ)))]
          have hmul_exp : ((((h m - k m + 1 : ℕ) ^ i : ℕ) : ℝ) / (((h m + 1 : ℕ) ^ i : ℕ) : ℝ)) ≤
              Real.exp (-((i : ℝ) * (f i : ℝ) / (f (i + 1) : ℝ))) := by
            rw [Nat.cast_pow, Nat.cast_pow, ← div_pow]
            exact (pow_le_pow_left₀ (by positivity) (hbase.trans hexp1) i).trans_eq
              (by rw [← Real.exp_nat_mul]; congr 1; ring)
          have hδ_enn := hI₀ i ((le_max_right 2 I₀).trans hi_ge)
          rw [ennreal_ratio_eq_ofReal (hfpos (i + 1) (by omega))] at hδ_enn
          have := (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hδ_pos.le).mp hδ_enn
          exact (hmul_exp.trans (Real.exp_le_exp.mpr (by linarith))).trans (le_max_right _ _)
      linarith [le_of_tendsto hlim hratio_ev, max_lt (by norm_num : (1 / 2 : ℝ) < 1)
        (Real.exp_lt_one_iff.mpr (by linarith : -δ < 0))]
  tfae_have 1 → 3 := fun ⟨_, htend⟩ ↦ by
    let p : ℕ → ℝ := fun j ↦ if j = 0 then 1 else (f (j + 1) : ℝ) / ((j : ℝ) * (f j : ℝ))
    refine ⟨p, fun j hj ↦ ?_, tendsto_atTop_atTop.mpr fun M ↦ ?_, fun n hn ↦ ?_⟩
    · simp only [p, show j ≠ 0 by omega, ↓reduceIte]
      exact div_pos (Nat.cast_pos.mpr (hfpos (j + 1) (by omega)))
        (mul_pos (Nat.cast_pos.mpr (by omega)) (Nat.cast_pos.mpr (hfpos j hj)))
    · let M' : ℝ := max 1 M; have hM' : 0 < M' := lt_of_lt_of_le zero_lt_one (le_max_left 1 M)
      obtain ⟨N, hN⟩ := eventually_atTop.mp
        (htend.eventually (gt_mem_nhds (ENNReal.ofReal_pos.mpr (inv_pos.mpr hM'))))
      refine ⟨max 1 N, fun j hj ↦ ?_⟩
      have hj1 : 1 ≤ j := (le_max_left 1 N).trans hj
      have hfj1_pos : (0 : ℝ) < (f (j + 1) : ℝ) := Nat.cast_pos.mpr (hfpos (j + 1) (by omega))
      have hlt_enn := hN j ((le_max_right 1 N).trans hj)
      rw [ennreal_ratio_eq_ofReal (hfpos (j + 1) (by omega))] at hlt_enn
      have hlt_real := (ENNReal.ofReal_lt_ofReal_iff (inv_pos.mpr hM')).mp hlt_enn
      have hdiv_pos : 0 < (j : ℝ) * (f j : ℝ) / (f (j + 1) : ℝ) :=
        div_pos (mul_pos (Nat.cast_pos.mpr hj1) (Nat.cast_pos.mpr (hfpos j hj1))) hfj1_pos
      have hinv : M' < ((j : ℝ) * (f j : ℝ) / (f (j + 1) : ℝ))⁻¹ := by
        simpa only [inv_inv] using (inv_lt_inv₀ (inv_pos.mpr hM') hdiv_pos).mpr hlt_real
      rw [inv_div] at hinv; simp only [p, show j ≠ 0 by omega, ↓reduceIte]
      exact (le_max_right 1 M).trans hinv.le
    · induction n, hn using Nat.le_induction with
      | base => simp
      | succ n hn ih =>
        rw [Nat.add_sub_cancel, factorial_prod_succ_eq hn, ← ih]
        simp only [p, show n ≠ 0 by omega, ↓reduceIte]
        field_simp [Nat.cast_ne_zero.mpr (by omega : n ≠ 0),
          Nat.cast_ne_zero.mpr (Nat.ne_of_gt (hfpos n hn))]
  tfae_have 3 → 1 := by
    rintro ⟨p, hp_pos, hp_top, hp_eq⟩
    have hzero_enn : Tendsto (fun i : ℕ ↦ ENNReal.ofReal (p i)⁻¹) atTop (𝓝 0) := by
      simpa [Function.comp_def, ENNReal.ofReal_zero] using
        ENNReal.tendsto_ofReal (tendsto_inv_atTop_zero.comp hp_top)
    refine ⟨hfpos, hzero_enn.congr' ((eventually_ge_atTop 1).mono fun i hi ↦ ?_)⟩
    dsimp only; rw [ennreal_ratio_eq_ofReal (hfpos (i + 1) (by omega))]; congr 1
    have h1 := hp_eq i hi; have h2 := hp_eq (i + 1) (by omega)
    rw [Nat.add_sub_cancel, factorial_prod_succ_eq hi, ← h1] at h2
    rw [h2]; field_simp [(hp_pos i hi).ne', (Nat.cast_pos.mpr hi).ne',
      (Nat.cast_pos.mpr (hfpos i hi)).ne']
  tfae_finish

end Papers.arxiv_2312_11379
