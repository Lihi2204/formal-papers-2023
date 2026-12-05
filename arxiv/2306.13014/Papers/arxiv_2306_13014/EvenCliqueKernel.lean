module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vishesh Jain, Marcus Michelen, Fan Wei,
   "The Binomial Random Graph is a Bad Inducer", arXiv:2306.13014,
   https://arxiv.org/abs/2306.13014, DOI: https://doi.org/10.1002/rsa.70067. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.ZMod.Basic
public import Papers.arxiv_2306_13014.KeyKernelAlgebra

import Mathlib.Algebra.Field.ZMod

/-!
# Jagger–Šťovíček–Thomason Even-Clique Kernel

This module formalizes the characteristic-`2` Jagger–Šťovíček–Thomason `4`-cell symmetric kernel
`evenCliqueKernel` on `(I, volume)` for all even clique sizes `z ≥ 2` under standard Lean axioms,
corresponding to the even-`z` case of Proposition 3.4 in
*The Binomial Random Graph is a Bad Inducer* (`arXiv:2306.13014`).

## Main declarations

- `Papers.arxiv_2306_13014.jstQuadForm`, `Papers.arxiv_2306_13014.jstQuadForm_def`,
  `Papers.arxiv_2306_13014.jstQuadForm_apply`: anisotropic quadratic form
  `q(a, b) = a ^ 2 + a * b + b ^ 2` on `𝔽₂²`.
- `Papers.arxiv_2306_13014.jstSympForm`, `Papers.arxiv_2306_13014.jstSympForm_def`,
  `Papers.arxiv_2306_13014.jstSympForm_apply`: nondegenerate symplectic form
  `B((a, b), (c, d)) = a * d + b * c` on `𝔽₂²`.
- `Papers.arxiv_2306_13014.evenCliqueKernel`,
  `Papers.arxiv_2306_13014.evenCliqueKernel_def`,
  `Papers.arxiv_2306_13014.evenCliqueKernel_mem_Icc`: `4`-cell step kernel
  `U(x, y) = (-1) ^ q(x + y)` on `(I, volume)` taking values in `[-1, 1]`.
- `Papers.arxiv_2306_13014.kernelHomDensity_top_evenCliqueKernel`: exact evaluation
  `t(K_z, evenCliqueKernel) = -1 / 2` for every even `z ≥ 2`.
- `Papers.arxiv_2306_13014.abs_kernelHomDensity_evenCliqueKernel_le`: uniform bound
  `|t(G, evenCliqueKernel)| ≤ 1 / 4` for every non-clique `G` with minimum degree at least `2`.
- `Papers.arxiv_2306_13014.exists_evenCliqueKernel_lt_zero`: simultaneous negativity
  `t(K_z, evenCliqueKernel) + |t(G, evenCliqueKernel)| < 0`.

## Source correspondence

- `main.tex`:
  Case `z ≥ 4` even (and `z = 2`) via the `4`-cell Jagger–Šťovíček–Thomason `𝔽₂²` kernel.

## Formalization notes

None.
-/

public section

noncomputable section

open MeasureTheory Set TauCeti.DenseGraphLimits

open scoped Matrix unitInterval

namespace Papers.arxiv_2306_13014

section EvenCliques

/-- The anisotropic quadratic form `q(a, b) = a ^ 2 + a * b + b ^ 2` on `𝔽₂²`. -/
def jstQuadForm (v : ZMod 2 × ZMod 2) : ZMod 2 :=
  v.1 * v.1 + v.1 * v.2 + v.2 * v.2

/-- Definitional formula for `jstQuadForm`. -/
theorem jstQuadForm_def :
    jstQuadForm = fun v : ZMod 2 × ZMod 2 ↦ v.1 * v.1 + v.1 * v.2 + v.2 * v.2 := by
  unfold jstQuadForm
  rfl

/-- Pointwise evaluation of `jstQuadForm`. -/
@[simp, grind =]
theorem jstQuadForm_apply (v : ZMod 2 × ZMod 2) :
    jstQuadForm v = v.1 * v.1 + v.1 * v.2 + v.2 * v.2 := by
  unfold jstQuadForm
  rfl

/-- The standard nondegenerate symplectic bilinear form `B((a, b), (c, d)) = a * d + b * c` on
`𝔽₂²`. -/
def jstSympForm (u v : ZMod 2 × ZMod 2) : ZMod 2 :=
  u.1 * v.2 + u.2 * v.1

/-- Definitional formula for `jstSympForm`. -/
theorem jstSympForm_def :
    jstSympForm = fun u v : ZMod 2 × ZMod 2 ↦ u.1 * v.2 + u.2 * v.1 := by
  unfold jstSympForm
  rfl

/-- Pointwise evaluation of `jstSympForm`. -/
@[simp, grind =]
theorem jstSympForm_apply (u v : ZMod 2 × ZMod 2) :
    jstSympForm u v = u.1 * v.2 + u.2 * v.1 := by
  unfold jstSympForm
  rfl

private theorem jstQuadForm_add (u v : ZMod 2 × ZMod 2) :
    jstQuadForm (u + v) = jstQuadForm u + jstQuadForm v + jstSympForm u v := by
  revert u v; decide

private theorem jstSympForm_add_left (u₁ u₂ v : ZMod 2 × ZMod 2) :
    jstSympForm (u₁ + u₂) v = jstSympForm u₁ v + jstSympForm u₂ v := by
  simp only [jstSympForm, Prod.fst_add, Prod.snd_add]; ring

private theorem jstSympForm_add_right (u v₁ v₂ : ZMod 2 × ZMod 2) :
    jstSympForm u (v₁ + v₂) = jstSympForm u v₁ + jstSympForm u v₂ := by
  simp only [jstSympForm, Prod.fst_add, Prod.snd_add]; ring

private theorem neg_one_pow_zmod_add (a b : ZMod 2) :
    (-1 : ℝ) ^ (a + b).val = (-1 : ℝ) ^ a.val * (-1 : ℝ) ^ b.val := by
  have h2 (x : ZMod 2) : x = 0 ∨ x = 1 := by revert x; decide
  rcases h2 a with rfl | rfl <;> rcases h2 b with rfl | rfl <;>
    simp only [ZMod.val_add, ZMod.val_zero, ZMod.val_one] <;> norm_num

private theorem neg_one_pow_zmod_sum {ι : Type*} (s : Finset ι) (f : ι → ZMod 2) :
    (-1 : ℝ) ^ (∑ i ∈ s, f i).val = ∏ i ∈ s, (-1 : ℝ) ^ (f i).val := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.prod_insert ha, neg_one_pow_zmod_add, ih]

private theorem zmod_two_add_self (a : ZMod 2) : a + a = 0 := by revert a; decide

private theorem zmod_two_sq_eq (a : ZMod 2) : a * a = a := by revert a; decide

/-- The `4`-cell Jagger–Šťovíček–Thomason kernel `U(x, y) = (-1) ^ q(x + y)` on `𝔽₂²`, realized
on `(I, volume)` via `finiteStepKernel`. -/
def evenCliqueKernel : SymmKernel I (volume : Measure I) :=
  finiteStepKernel (ZMod 2 × ZMod 2) (fun x y ↦ (-1 : ℝ) ^ (jstQuadForm (x + y)).val)
    fun x y ↦ congrArg (fun v ↦ (-1 : ℝ) ^ (jstQuadForm v).val) (add_comm x y)

/-- Definitional formula for `evenCliqueKernel`. -/
theorem evenCliqueKernel_def :
    evenCliqueKernel =
      finiteStepKernel (ZMod 2 × ZMod 2) (fun x y ↦ (-1 : ℝ) ^ (jstQuadForm (x + y)).val)
        fun x y ↦ congrArg (fun v ↦ (-1 : ℝ) ^ (jstQuadForm v).val) (add_comm x y) := by
  unfold evenCliqueKernel
  rfl

/-- `evenCliqueKernel` takes values in `[-1, 1]`. -/
theorem evenCliqueKernel_mem_Icc (x y : I) :
    evenCliqueKernel x y ∈ Set.Icc (-1 : ℝ) 1 := by
  refine finiteStepKernel_mem_Icc _ _ _ (fun a b ↦ ?_) x y
  rcases neg_one_pow_eq_or ℝ (jstQuadForm (a + b)).val with h | h <;> rw [h] <;> norm_num

private theorem sum_edgeFinset_top_jstQuadForm {z : ℕ} (hz : 2 ≤ z) (heven : Even z)
    (x : Fin z → ZMod 2 × ZMod 2) :
    (∑ e ∈ (⊤ : SimpleGraph (Fin z)).edgeFinset,
        Sym2.lift ⟨fun a b ↦ jstQuadForm (x a + x b),
          fun a b ↦ by dsimp only; rw [add_comm (x a) (x b)]⟩ e) =
      jstQuadForm (∑ i : Fin z, x i) := by
  classical
  let ltPairs : Finset (Fin z × Fin z) := Finset.univ.filter fun p ↦ p.1 < p.2
  let gtPairs : Finset (Fin z × Fin z) := Finset.univ.filter fun p ↦ p.2 < p.1
  let nePairs : Finset (Fin z × Fin z) := Finset.univ.filter fun p ↦ p.1 ≠ p.2
  have hbij :
      (∑ e ∈ (⊤ : SimpleGraph (Fin z)).edgeFinset,
          Sym2.lift ⟨fun a b ↦ jstQuadForm (x a + x b),
            fun a b ↦ by dsimp only; rw [add_comm (x a) (x b)]⟩ e) =
        ∑ p ∈ ltPairs, jstQuadForm (x p.1 + x p.2) := by
    symm
    refine Finset.sum_bij (fun p _ ↦ s(p.1, p.2))
      (fun p hp ↦ by rw [Finset.mem_filter] at hp; simp [hp.2.ne])
      (fun p₁ hp₁ p₂ hp₂ h ↦ ?_) (fun e he ↦ ?_) (fun _ _ ↦ rfl)
    · rw [Finset.mem_filter] at hp₁ hp₂
      rw [Sym2.eq_iff] at h
      rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Prod.ext h1 h2
      · exact False.elim (lt_asymm hp₁.2 (h1 ▸ h2 ▸ hp₂.2))
    · induction e using Sym2.ind with
      | _ a b =>
        simp only [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet,
          SimpleGraph.top_adj] at he
        rcases lt_or_gt_of_ne he with hab | hba
        · exact ⟨(a, b), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hab⟩, rfl⟩
        · exact ⟨(b, a), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hba⟩, Sym2.eq_swap⟩
  rw [hbij]
  have hexp :
      (∑ p ∈ ltPairs, jstQuadForm (x p.1 + x p.2)) =
        (∑ p ∈ ltPairs, (jstQuadForm (x p.1) + jstQuadForm (x p.2))) +
          ∑ p ∈ ltPairs, jstSympForm (x p.1) (x p.2) := by
    simp_rw [jstQuadForm_add, Finset.sum_add_distrib]
  rw [hexp]
  have hswap (f : Fin z × Fin z → ZMod 2) :
      (∑ p ∈ ltPairs, f (p.2, p.1)) = ∑ p ∈ gtPairs, f p :=
    Finset.sum_bij (fun p _ ↦ (p.2, p.1))
      (fun p hp ↦ by simpa [ltPairs, gtPairs] using hp)
      (fun _ _ _ _ h ↦ Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h))
      (fun q hq ↦ ⟨(q.2, q.1), by simpa [ltPairs, gtPairs] using hq, rfl⟩)
      (fun _ _ ↦ rfl)
  have hsplit (f : Fin z × Fin z → ZMod 2) :
      (∑ p ∈ ltPairs, f p) + (∑ p ∈ gtPairs, f p) = ∑ p ∈ nePairs, f p := by
    have hdisj : Disjoint ltPairs gtPairs := by
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      rw [Finset.mem_filter] at hp1 hp2
      exact lt_asymm hp1.2 hp2.2
    rw [← Finset.sum_union hdisj]
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext p
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, ltPairs, gtPairs,
      nePairs]
    exact ⟨fun h ↦ h.elim ne_of_lt ne_of_gt, lt_or_gt_of_ne⟩
  have hdiag_part :
      (∑ p ∈ ltPairs, (jstQuadForm (x p.1) + jstQuadForm (x p.2))) =
        ∑ i : Fin z, jstQuadForm (x i) := by
    rw [Finset.sum_add_distrib, hswap fun p ↦ jstQuadForm (x p.1),
      hsplit fun p ↦ jstQuadForm (x p.1)]
    have hne : (∑ p ∈ nePairs, jstQuadForm (x p.1)) =
        ∑ i : Fin z, ∑ _j ∈ Finset.univ.erase i, jstQuadForm (x i) := by
      rw [show nePairs = (Finset.univ : Finset (Fin z × Fin z)).filter (fun p ↦ p.2 ≠ p.1) by
        ext p; simp [nePairs, ne_comm], Finset.sum_filter, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero]
      exact Finset.sum_congr (by ext j; simp) fun _ _ ↦ rfl
    rw [hne]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    have hodd : Odd (z - 1) := by obtain ⟨m, rfl⟩ := heven; exact ⟨m - 1, by omega⟩
    rw [ZMod.natCast_eq_one_iff_odd.mpr hodd, one_mul]
  have hsymp_part :
      (∑ p ∈ ltPairs, jstSympForm (x p.1) (x p.2)) =
        (∑ i : Fin z, (x i).1) * (∑ j : Fin z, (x j).2) +
          ∑ i : Fin z, (x i).1 * (x i).2 := by
    have hcomm : (∑ p ∈ ltPairs, jstSympForm (x p.1) (x p.2)) =
        (∑ p ∈ ltPairs, (x p.1).1 * (x p.2).2) +
          (∑ p ∈ ltPairs, (x p.2).1 * (x p.1).2) := by
      simp only [jstSympForm, Finset.sum_add_distrib]
      congr 1
      exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
    rw [hcomm, hswap fun p ↦ (x p.1).1 * (x p.2).2,
      hsplit fun p ↦ (x p.1).1 * (x p.2).2]
    have hne : (∑ p ∈ nePairs, (x p.1).1 * (x p.2).2) +
        (∑ i : Fin z, (x i).1 * (x i).2) =
        (∑ i : Fin z, (x i).1) * (∑ j : Fin z, (x j).2) := by
      have hall : (∑ p : Fin z × Fin z, (x p.1).1 * (x p.2).2) =
          (∑ i : Fin z, (x i).1) * (∑ j : Fin z, (x j).2) := by
        rw [Fintype.sum_prod_type, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        dsimp only
        rw [← Finset.mul_sum]
      rw [← hall, ← Finset.sum_filter_add_sum_filter_not Finset.univ
        (fun p : Fin z × Fin z ↦ p.1 ≠ p.2)]
      congr 1
      rw [Finset.sum_filter, Fintype.sum_prod_type]
      exact Finset.sum_congr rfl fun i _ ↦ by simp
    calc (∑ p ∈ nePairs, (x p.1).1 * (x p.2).2)
        = (∑ p ∈ nePairs, (x p.1).1 * (x p.2).2) +
            ((∑ i : Fin z, (x i).1 * (x i).2) + (∑ i : Fin z, (x i).1 * (x i).2)) := by
          rw [zmod_two_add_self, add_zero]
      _ = ((∑ p ∈ nePairs, (x p.1).1 * (x p.2).2) + (∑ i : Fin z, (x i).1 * (x i).2)) +
            (∑ i : Fin z, (x i).1 * (x i).2) := by ring
      _ = _ := by rw [hne]
  have hsum_q : (∑ i : Fin z, jstQuadForm (x i)) =
      (∑ i : Fin z, (x i).1) + (∑ i : Fin z, (x i).2) + ∑ i : Fin z, (x i).1 * (x i).2 := by
    simp only [jstQuadForm, zmod_two_sq_eq, Finset.sum_add_distrib]
    ring
  have hfst : (∑ i : Fin z, x i).1 = ∑ i : Fin z, (x i).1 :=
    map_sum (AddMonoidHom.fst (ZMod 2) (ZMod 2)) x Finset.univ
  have hsnd : (∑ i : Fin z, x i).2 = ∑ i : Fin z, (x i).2 :=
    map_sum (AddMonoidHom.snd (ZMod 2) (ZMod 2)) x Finset.univ
  rw [hdiag_part, hsymp_part, hsum_q]
  calc (∑ i : Fin z, (x i).1) + (∑ i : Fin z, (x i).2) + (∑ i : Fin z, (x i).1 * (x i).2) +
        ((∑ i : Fin z, (x i).1) * (∑ j : Fin z, (x j).2) + ∑ i : Fin z, (x i).1 * (x i).2)
      = (∑ i : Fin z, (x i).1) * (∑ j : Fin z, (x j).2) +
          ((∑ i : Fin z, (x i).1) + (∑ i : Fin z, (x i).2)) +
          ((∑ i : Fin z, (x i).1 * (x i).2) + (∑ i : Fin z, (x i).1 * (x i).2)) := by ring
    _ = jstQuadForm (∑ i : Fin z, x i) := by
        rw [zmod_two_add_self, add_zero]
        simp only [jstQuadForm, zmod_two_sq_eq, hfst, hsnd]
        ring

private theorem sum_neg_one_pow_jstQuadForm :
    (∑ v : ZMod 2 × ZMod 2, (-1 : ℝ) ^ (jstQuadForm v).val) = -2 := by
  have hsum2 (f : ZMod 2 → ℝ) : (∑ x : ZMod 2, f x) = f 0 + f 1 := Fin.sum_univ_two f
  rw [Fintype.sum_prod_type, hsum2]
  simp_rw [hsum2, jstQuadForm, ZMod.val_add, ZMod.val_mul, ZMod.val_zero, ZMod.val_one]
  norm_num

/-- For every even integer `z ≥ 2`, `kernelHomDensity (⊤ : SimpleGraph (Fin z)) evenCliqueKernel`
equals `-1 / 2`. -/
theorem kernelHomDensity_top_evenCliqueKernel (z : ℕ) (hz : 2 ≤ z) (heven : Even z) :
    kernelHomDensity (⊤ : SimpleGraph (Fin z)) evenCliqueKernel = -(1 / 2 : ℝ) := by
  classical
  rw [evenCliqueKernel_def, kernelHomDensity_finiteStepKernel]
  have hcardV : Fintype.card (ZMod 2 × ZMod 2) = 4 := by decide
  have hterm (x : Fin z → ZMod 2 × ZMod 2) :
      (∏ e ∈ (⊤ : SimpleGraph (Fin z)).edgeFinset,
          sym2Eval (fun a b ↦ (-1 : ℝ) ^ (jstQuadForm (a + b)).val)
            (fun a b ↦ congrArg (fun v ↦ (-1 : ℝ) ^ (jstQuadForm v).val) (add_comm a b))
            x e) =
        (-1 : ℝ) ^ (jstQuadForm (∑ i : Fin z, x i)).val := by
    rw [← sum_edgeFinset_top_jstQuadForm hz heven x, neg_one_pow_zmod_sum]
    refine Finset.prod_congr rfl fun e _ ↦ ?_
    induction e using Sym2.ind with | _ a b => simp
  simp_rw [hterm]
  cases z with
  | zero => omega
  | succ m =>
    let eSum :
        (Fin (m + 1) → ZMod 2 × ZMod 2) ≃ (ZMod 2 × ZMod 2) × (Fin m → ZMod 2 × ZMod 2) :=
      { toFun := fun x ↦ (∑ i : Fin (m + 1), x i, Fin.tail x)
        invFun := fun p ↦ Fin.cons (p.1 - ∑ i : Fin m, p.2 i) p.2
        left_inv := fun x ↦ funext fun i ↦ Fin.cases
          (by dsimp only; rw [Fin.cons_zero, Fin.sum_univ_succ]; exact add_sub_cancel_right _ _)
          (fun _ ↦ rfl) i
        right_inv := fun p ↦ Prod.ext (by simp [Fin.sum_univ_succ]) rfl }
    have hsum_eq :
        (∑ x : Fin (m + 1) → ZMod 2 × ZMod 2, (-1 : ℝ) ^ (jstQuadForm (∑ i, x i)).val) =
          ∑ p : (ZMod 2 × ZMod 2) × (Fin m → ZMod 2 × ZMod 2),
            (-1 : ℝ) ^ (jstQuadForm p.1).val :=
      Fintype.sum_equiv eSum _ _ fun _ ↦ rfl
    rw [hsum_eq, Fintype.sum_prod_type, Finset.sum_comm]
    have hconst :
        (∑ _x' : Fin m → ZMod 2 × ZMod 2,
            ∑ v : ZMod 2 × ZMod 2, (-1 : ℝ) ^ (jstQuadForm v).val) =
          (4 : ℝ) ^ m * ∑ v : ZMod 2 × ZMod 2, (-1 : ℝ) ^ (jstQuadForm v).val := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, hcardV,
        nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
    rw [hconst, sum_neg_one_pow_jstQuadForm, hcardV, Fintype.card_fin]
    have h4m : (4 : ℝ) ^ m ≠ 0 := by positivity
    rw [pow_succ', mul_inv, mul_assoc]
    field_simp [h4m]
    norm_num
    ring

private def adjModTwoMatrix {W : Type*} [Fintype W] [DecidableEq W] (G : SimpleGraph W)
    [DecidableRel G.Adj] : Matrix W W (ZMod 2) :=
  Matrix.of fun u v ↦ if u = v then (G.degree u : ZMod 2) else if G.Adj u v then 1 else 0

private theorem two_le_rank_adjModTwoMatrix {W : Type*} [Fintype W] [DecidableEq W]
    (G : SimpleGraph W) [DecidableRel G.Adj]
    (hdeg : ∀ v : W, 2 ≤ Nat.card (G.neighborSet v)) (hG : G ≠ ⊤) :
    2 ≤ (adjModTwoMatrix G).rank := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hM₂_symm : (adjModTwoMatrix G).IsSymm := by
    ext u v
    simp only [Matrix.transpose_apply, adjModTwoMatrix, Matrix.of_apply]
    by_cases huv : u = v
    · subst huv; rfl
    · simp [huv, Ne.symm huv, G.adj_comm]
  have hM₂_row (i : W) : ∃ j : W, adjModTwoMatrix G i j ≠ 0 := by
    have hpos : 0 < G.degree i :=
      lt_of_lt_of_le (by norm_num) (two_le_degree_of_two_le_natCard G hdeg i)
    rw [← G.card_neighborFinset_eq_degree, Finset.card_pos] at hpos
    obtain ⟨j, hj⟩ := hpos
    rw [SimpleGraph.mem_neighborFinset] at hj
    exact ⟨j, by simp [adjModTwoMatrix, G.ne_of_adj hj, hj]⟩
  have : Nonempty W := nonempty_of_ne_top hG
  by_contra hrk
  have hrk1 : (adjModTwoMatrix G).rank ≤ 1 := by omega
  have hall := exists_ne_zero_entry_of_rank_le_one hM₂_symm hM₂_row hrk1
  obtain ⟨u, v, huv, hnadj⟩ := exists_not_adj_of_ne_top hG
  exact hall u v (by simp [adjModTwoMatrix, huv, hnadj])

private theorem sum_neg_one_pow_jstSympForm (z : ZMod 2 × ZMod 2) :
    (∑ a : ZMod 2 × ZMod 2, (-1 : ℝ) ^ (jstSympForm a z).val) =
      if z = 0 then (4 : ℝ) else 0 := by
  have hsum2 (f : ZMod 2 → ℝ) : (∑ x : ZMod 2, f x) = f 0 + f 1 := Fin.sum_univ_two f
  have h2 (a : ZMod 2) : a = 0 ∨ a = 1 := by revert a; decide
  rcases z with ⟨z1, z2⟩
  rw [Fintype.sum_prod_type, hsum2]
  simp_rw [hsum2, jstSympForm]
  rcases h2 z1 with rfl | rfl <;> rcases h2 z2 with rfl | rfl <;>
    simp [ZMod.val_add, ZMod.val_zero, ZMod.val_one]; norm_num

private theorem sum_pi_neg_one_pow_jstSympForm {W : Type*} [Fintype W] [DecidableEq W]
    (y : W → ZMod 2 × ZMod 2) :
    (∑ x : W → ZMod 2 × ZMod 2, (-1 : ℝ) ^ (∑ u : W, jstSympForm (x u) (y u)).val) =
      if ∀ u : W, y u = 0 then (4 : ℝ) ^ Fintype.card W else 0 := by
  have hprod_term (x : W → ZMod 2 × ZMod 2) :
      (-1 : ℝ) ^ (∑ u : W, jstSympForm (x u) (y u)).val =
        ∏ u : W, (-1 : ℝ) ^ (jstSympForm (x u) (y u)).val :=
    neg_one_pow_zmod_sum Finset.univ fun u ↦ jstSympForm (x u) (y u)
  simp_rw [hprod_term]
  rw [← Fintype.prod_sum fun u z ↦ (-1 : ℝ) ^ (jstSympForm z (y u)).val]
  simp_rw [sum_neg_one_pow_jstSympForm]
  by_cases hy : ∀ u : W, y u = 0
  · simp [hy, Finset.prod_const]
  · simp only [hy, ite_false]
    push Not at hy
    obtain ⟨u₀, hu₀⟩ := hy
    exact Finset.prod_eq_zero (Finset.mem_univ u₀) (ite_eq_right fun h ↦ (hu₀ h).elim)

private theorem jstQuadForm_edgeSum_add_self {W : Type*} [Fintype W] [DecidableEq W]
    (G : SimpleGraph W) [DecidableRel G.Adj] (x h : W → ZMod 2 × ZMod 2) :
    let Φ : (W → ZMod 2 × ZMod 2) → ZMod 2 := fun y ↦
      ∑ e ∈ G.edgeFinset, Sym2.lift ⟨fun a b ↦ jstQuadForm (y a + y b),
        fun a b ↦ by dsimp only; rw [add_comm (y a) (y b)]⟩ e
    Φ (x + h) + Φ x = Φ h +
      ∑ u : W, jstSympForm (x u)
        ((adjModTwoMatrix G *ᵥ fun v ↦ (h v).1) u,
         (adjModTwoMatrix G *ᵥ fun v ↦ (h v).2) u) := by
  intro Φ
  have hdiff : Φ (x + h) + Φ x = Φ h +
      ∑ e ∈ G.edgeFinset, Sym2.lift ⟨fun a b ↦ jstSympForm (x a + x b) (h a + h b),
        fun a b ↦ by dsimp only; rw [add_comm (x a) (x b), add_comm (h a) (h b)]⟩ e := by
    simp only [Φ, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    induction e using Sym2.ind with
    | _ a b =>
      simp only [Sym2.lift_mk, Pi.add_apply]
      rw [show x a + h a + (x b + h b) = (x a + x b) + (h a + h b) by abel, jstQuadForm_add]
      calc jstQuadForm (x a + x b) + jstQuadForm (h a + h b) +
            jstSympForm (x a + x b) (h a + h b) + jstQuadForm (x a + x b)
          = (jstQuadForm (x a + x b) + jstQuadForm (x a + x b)) +
              (jstQuadForm (h a + h b) + jstSympForm (x a + x b) (h a + h b)) := by ring
        _ = jstQuadForm (h a + h b) + jstSympForm (x a + x b) (h a + h b) := by
            rw [zmod_two_add_self, zero_add]
  rw [hdiff]
  congr 1
  have hbilin := sum_edgeFinset_bilin_eval G jstSympForm jstSympForm_add_left
    jstSympForm_add_right (fun _ ↦ (1 : ZMod 2)) x h
  simp only [one_mul] at hbilin
  rw [hbilin]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  have hentry (v : W) :
      (∑ e ∈ G.edgeFinset, if u ∈ e ∧ v ∈ e then (1 : ZMod 2) else 0) =
        adjModTwoMatrix G u v := by
    simpa [adjModTwoMatrix] using sum_edgeFinset_ite_mem_eq_nat G u v
  simp_rw [hentry]
  simp only [Matrix.mulVec, dotProduct, jstSympForm, Finset.mul_sum]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun _ _ ↦ by ring

private theorem card_ker_adjModTwoMatrix_pair_le {W : Type*} [Fintype W] [DecidableEq W]
    (G : SimpleGraph W) [DecidableRel G.Adj]
    (hdeg : ∀ v : W, 2 ≤ Nat.card (G.neighborSet v)) (hG : G ≠ ⊤) :
    (Finset.univ.filter fun h : W → ZMod 2 × ZMod 2 ↦
      adjModTwoMatrix G *ᵥ (fun v ↦ (h v).1) = 0 ∧
      adjModTwoMatrix G *ᵥ (fun v ↦ (h v).2) = 0).card ≤
      4 ^ (Fintype.card W - 2) := by
  classical
  let M₂ := adjModTwoMatrix G
  have hM₂_rank : 2 ≤ M₂.rank := two_le_rank_adjModTwoMatrix G hdeg hG
  let eKer : {h : W → ZMod 2 × ZMod 2 //
        M₂ *ᵥ (fun v ↦ (h v).1) = 0 ∧ M₂ *ᵥ (fun v ↦ (h v).2) = 0} ≃
      LinearMap.ker M₂.mulVecLin × LinearMap.ker M₂.mulVecLin :=
    { toFun := fun h ↦
        (⟨fun v ↦ (h.1 v).1, h.2.1⟩, ⟨fun v ↦ (h.1 v).2, h.2.2⟩)
      invFun := fun p ↦
        ⟨fun v ↦ (p.1.1 v, p.2.1 v), p.1.2, p.2.2⟩
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ ↦ rfl }
  rw [← Fintype.card_subtype]
  have hcard_eq : Fintype.card {h : W → ZMod 2 × ZMod 2 //
        M₂ *ᵥ (fun v ↦ (h v).1) = 0 ∧ M₂ *ᵥ (fun v ↦ (h v).2) = 0} =
      4 ^ (Fintype.card W - M₂.rank) := by
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    rw [Fintype.card_congr eKer, Fintype.card_prod, card_ker_mulVecLin M₂, ZMod.card, ← mul_pow]
    norm_num
  calc Fintype.card {h : W → ZMod 2 × ZMod 2 //
          M₂ *ᵥ (fun v ↦ (h v).1) = 0 ∧ M₂ *ᵥ (fun v ↦ (h v).2) = 0}
      = 4 ^ (Fintype.card W - M₂.rank) := hcard_eq
    _ ≤ 4 ^ (Fintype.card W - 2) := Nat.pow_le_pow_right (by norm_num) (by omega)

/-- Every non-clique graph `G` with minimum degree at least `2` satisfies
`|kernelHomDensity G evenCliqueKernel| ≤ 1 / 4`. -/
theorem abs_kernelHomDensity_evenCliqueKernel_le {W : Type*} [Fintype W] (G : SimpleGraph W)
    (hdeg : ∀ v : W, 2 ≤ Nat.card (G.neighborSet v)) (hG : G ≠ ⊤) :
    |kernelHomDensity G evenCliqueKernel| ≤ (1 / 4 : ℝ) := by
  classical
  rw [evenCliqueKernel_def, kernelHomDensity_finiteStepKernel]
  have hcardV : Fintype.card (ZMod 2 × ZMod 2) = 4 := by decide
  rw [hcardV]
  let Φ : (W → ZMod 2 × ZMod 2) → ZMod 2 := fun x ↦
    ∑ e ∈ G.edgeFinset, Sym2.lift ⟨fun a b ↦ jstQuadForm (x a + x b),
      fun a b ↦ by dsimp only; rw [add_comm (x a) (x b)]⟩ e
  let S : ℝ := ∑ x : W → ZMod 2 × ZMod 2, (-1 : ℝ) ^ (Φ x).val
  have hsum_eq :
      (∑ x : W → ZMod 2 × ZMod 2, ∏ e ∈ G.edgeFinset,
          sym2Eval (fun a b ↦ (-1 : ℝ) ^ (jstQuadForm (a + b)).val)
            (fun a b ↦ congrArg (fun v ↦ (-1 : ℝ) ^ (jstQuadForm v).val) (add_comm a b))
            x e) = S := by
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [neg_one_pow_zmod_sum]
    refine Finset.prod_congr rfl fun e _ ↦ ?_
    induction e using Sym2.ind with | _ a b => simp
  rw [hsum_eq]
  let M₂ : Matrix W W (ZMod 2) := adjModTwoMatrix G
  have hS_sq : S ^ 2 =
      (4 : ℝ) ^ Fintype.card W *
        ∑ h : W → ZMod 2 × ZMod 2,
          if M₂ *ᵥ (fun v ↦ (h v).1) = 0 ∧ M₂ *ᵥ (fun v ↦ (h v).2) = 0 then
            (-1 : ℝ) ^ (Φ h).val
          else 0 := by
    have hshift (x : W → ZMod 2 × ZMod 2) :
        (∑ y : W → ZMod 2 × ZMod 2, (-1 : ℝ) ^ (Φ y).val) =
          ∑ h : W → ZMod 2 × ZMod 2, (-1 : ℝ) ^ (Φ (x + h)).val :=
      (Fintype.sum_equiv (Equiv.addLeft x) _ _ fun _ ↦ rfl).symm
    calc S ^ 2
        = ∑ x : W → ZMod 2 × ZMod 2, (-1 : ℝ) ^ (Φ x).val *
            ∑ y : W → ZMod 2 × ZMod 2, (-1 : ℝ) ^ (Φ y).val := by
          rw [sq, Finset.sum_mul_sum]
          simp_rw [Finset.mul_sum]
      _ = ∑ x : W → ZMod 2 × ZMod 2, ∑ h : W → ZMod 2 × ZMod 2,
            (-1 : ℝ) ^ (Φ x).val * (-1 : ℝ) ^ (Φ (x + h)).val := by
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          rw [hshift x, Finset.mul_sum]
      _ = ∑ h : W → ZMod 2 × ZMod 2, (-1 : ℝ) ^ (Φ h).val *
            ∑ x : W → ZMod 2 × ZMod 2,
              (-1 : ℝ) ^ (∑ u : W,
                jstSympForm (x u) ((M₂ *ᵥ fun v ↦ (h v).1) u, (M₂ *ᵥ fun v ↦ (h v).2) u)).val := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun h _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          rw [← neg_one_pow_zmod_add, add_comm (Φ x) (Φ (x + h)),
            jstQuadForm_edgeSum_add_self G x h, neg_one_pow_zmod_add]
      _ = ∑ h : W → ZMod 2 × ZMod 2, (-1 : ℝ) ^ (Φ h).val *
            (if M₂ *ᵥ (fun v ↦ (h v).1) = 0 ∧ M₂ *ᵥ (fun v ↦ (h v).2) = 0 then
              (4 : ℝ) ^ Fintype.card W else 0) := by
          refine Finset.sum_congr rfl fun h _ ↦ ?_
          rw [sum_pi_neg_one_pow_jstSympForm]
          congr 2
          simp [funext_iff, Prod.ext_iff, forall_and]
      _ = (4 : ℝ) ^ Fintype.card W *
            ∑ h : W → ZMod 2 × ZMod 2,
              if M₂ *ᵥ (fun v ↦ (h v).1) = 0 ∧ M₂ *ᵥ (fun v ↦ (h v).2) = 0 then
                (-1 : ℝ) ^ (Φ h).val
              else 0 := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun h _ ↦ ?_
          split_ifs <;> ring
  have hS_sq_le : S ^ 2 ≤ ((4 : ℝ) ^ Fintype.card W / 4) ^ 2 := by
    have hsum_le :
        (∑ h : W → ZMod 2 × ZMod 2,
            if M₂ *ᵥ (fun v ↦ (h v).1) = 0 ∧ M₂ *ᵥ (fun v ↦ (h v).2) = 0 then
              (-1 : ℝ) ^ (Φ h).val
            else 0) ≤
          (4 : ℝ) ^ (Fintype.card W - 2) := by
      calc (∑ h : W → ZMod 2 × ZMod 2,
              if M₂ *ᵥ (fun v ↦ (h v).1) = 0 ∧ M₂ *ᵥ (fun v ↦ (h v).2) = 0 then
                (-1 : ℝ) ^ (Φ h).val
              else 0)
          ≤ ∑ h : W → ZMod 2 × ZMod 2,
              if M₂ *ᵥ (fun v ↦ (h v).1) = 0 ∧ M₂ *ᵥ (fun v ↦ (h v).2) = 0 then
                (1 : ℝ) else 0 := by
            refine Finset.sum_le_sum fun h _ ↦ ?_
            split_ifs
            · rcases neg_one_pow_eq_or ℝ (Φ h).val with h1 | h1 <;> rw [h1]
              norm_num
            · exact le_rfl
        _ = ((Finset.univ.filter fun h : W → ZMod 2 × ZMod 2 ↦
              M₂ *ᵥ (fun v ↦ (h v).1) = 0 ∧ M₂ *ᵥ (fun v ↦ (h v).2) = 0).card : ℝ) := by
            simp [Finset.sum_boole]
        _ ≤ (4 : ℝ) ^ (Fintype.card W - 2) := by
            exact_mod_cast card_ker_adjModTwoMatrix_pair_le G hdeg hG
    have h4W : 4 ≤ Fintype.card W :=
      (four_le_card_edgeFinset_of_ne_top_of_two_le_degree G hdeg hG).1
    have hpow_eq : (4 : ℝ) ^ Fintype.card W * (4 : ℝ) ^ (Fintype.card W - 2) =
        ((4 : ℝ) ^ Fintype.card W / 4) ^ 2 := by
      set k := Fintype.card W - 2
      have hk : Fintype.card W = k + 2 := by omega
      rw [hk, pow_add, div_pow]; ring
    calc S ^ 2
        ≤ (4 : ℝ) ^ Fintype.card W * (4 : ℝ) ^ (Fintype.card W - 2) := by
          rw [hS_sq]
          exact mul_le_mul_of_nonneg_left hsum_le (by positivity)
      _ = ((4 : ℝ) ^ Fintype.card W / 4) ^ 2 := hpow_eq
  have hS_abs : |S| ≤ (4 : ℝ) ^ Fintype.card W / 4 := by
    rw [← sq_abs] at hS_sq_le
    exact le_of_sq_le_sq hS_sq_le (by positivity)
  rw [abs_mul, abs_inv, abs_of_pos (by positivity)]
  calc ((4 : ℝ) ^ Fintype.card W)⁻¹ * |S|
      ≤ ((4 : ℝ) ^ Fintype.card W)⁻¹ * ((4 : ℝ) ^ Fintype.card W / 4) :=
        mul_le_mul_of_nonneg_left hS_abs (by positivity)
    _ = 1 / 4 := by
        have hpos : (4 : ℝ) ^ Fintype.card W ≠ 0 := by positivity
        field_simp [hpos]

/-- For every even integer `z ≥ 2`, `evenCliqueKernel` satisfies
`t(K_z, evenCliqueKernel) + |t(G, evenCliqueKernel)| < 0` simultaneously for all non-clique graphs
`G` with minimum degree at least `2`. -/
theorem exists_evenCliqueKernel_lt_zero {z : ℕ} (hz : 2 ≤ z) (heven : Even z) {W : Type*}
    [Fintype W] (G : SimpleGraph W) (hdeg : ∀ v : W, 2 ≤ Nat.card (G.neighborSet v))
    (hG : G ≠ ⊤) :
    kernelHomDensity (⊤ : SimpleGraph (Fin z)) evenCliqueKernel +
      |kernelHomDensity G evenCliqueKernel| < 0 := by
  linarith [kernelHomDensity_top_evenCliqueKernel z hz heven,
    abs_kernelHomDensity_evenCliqueKernel_le G hdeg hG]

end EvenCliques

end Papers.arxiv_2306_13014
