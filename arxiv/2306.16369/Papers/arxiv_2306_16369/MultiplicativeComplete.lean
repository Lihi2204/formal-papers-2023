module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matthew Amy, "Complete Equational Theories
   for the Sum-Over-Paths with Unbalanced Amplitudes", arXiv:2306.16369,
   https://arxiv.org/abs/2306.16369, DOI: https://doi.org/10.4204/EPTCS.384.8. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Data.Nat.Prime.Defs
public import Papers.arxiv_2306_16369.MultiplicativeSOP

import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.List.Perm.Basic
import Mathlib.Tactic.Ring

/-!
# Field Completeness and Characteristic-2 Sharpness for Multiplicative Sums

Formalizes Theorem 4.3 (`thm:complete2`, `main.tex:609-618`) of Matthew Amy,
*Complete Equational Theories for the Sum-Over-Paths with Unbalanced Amplitudes*
(`arXiv:2306.16369`), proving completeness of `≡_ℱ` (`FEquiv`) for closed
multiplicative sum-over-paths over any field `F` with `(2 : F) ≠ 0`, together
with characteristic-2 counterexamples showing that `(2 : F) ≠ 0` is both
necessary for soundness of literal Rule `(A)` (`main.tex:571`) and necessary
for completeness of `FEquiv` whenever `n ≥ 1`.

## Main results

- `Papers.arxiv_2306_16369.FEquiv.to_normalForm`: every closed multiplicative
  sum-over-paths over a field `F` with `(2 : F) ≠ 0` is `FEquiv`-equivalent to
  its canonical normal form.
- `Papers.arxiv_2306_16369.multiplicative_complete`: Theorem 4.3
  (`thm:complete2`) with the sharp hypothesis `(2 : F) ≠ 0`.
- `Papers.arxiv_2306_16369.literal_ruleA_unsound_char_two`: counterexample
  showing that literal unguarded Rule `(A)` (`main.tex:571`) is unsound over
  every characteristic-2 field (for any choice of replacement scalar).
- `Papers.arxiv_2306_16369.multiplicative_incomplete_of_two_eq_zero`,
  `Papers.arxiv_2306_16369.multiplicative_incomplete_zmod2`, and
  `Papers.arxiv_2306_16369.multiplicative_complete_iff_two_ne_zero`: exact
  `iff` sharpness characterization for `n ≥ 1`.
-/

public section

namespace Papers.arxiv_2306_16369

namespace FEquiv

/-- Product `∏_{b ∈ ℤ₂^k} (c₀(b)^{¬ y} c₁(b)^y)^{(b = xs) · g}` used in the
bottom-up ortho + average elimination of internal variable `y` (`main.tex:600-606`). -/
private def pairProd {F : Type*} [Field F] {k : ℕ} (xs : Fin k → ℕ) (y : ℕ) (g : BoolExpr)
    (c₀ c₁ : (Fin k → Bool) → F) : FExpr F :=
  FExpr.listMul ((allBitstrings k).map fun b =>
    .pow (.mul (.pow (.const (c₀ b)) (BoolExpr.var y).neg) (.pow (.const (c₁ b)) (.var y)))
      (.mul (BoolExpr.bitEq xs b) g))

/-- Product `∏_{b ∈ ℤ₂^k} ((c₀(b) + c₁(b)) / 2)^{(b = xs) · g}` obtained after
applying Rules `(O)` and `(A)` (`main.tex:605`). -/
private def avgProd {F : Type*} [Field F] {k : ℕ} (xs : Fin k → ℕ) (g : BoolExpr)
    (c₀ c₁ : (Fin k → Bool) → F) : FExpr F :=
  FExpr.listMul ((allBitstrings k).map fun b =>
    .pow (.const ((c₀ b + c₁ b) / 2)) (.mul (BoolExpr.bitEq xs b) g))

private theorem fv_pairProd_subset {F : Type*} [Field F] {k : ℕ} (xs : Fin k → ℕ)
    (y : ℕ) (g : BoolExpr) (c₀ c₁ : (Fin k → Bool) → F) :
    (pairProd xs y g c₀ c₁).fv ⊆ insert y (Finset.univ.image xs ∪ g.fv) := by
  apply FExpr.fv_listMul_subset
  intro a ha
  simp only [List.mem_map] at ha
  rcases ha with ⟨b, _, rfl⟩
  intro v hv
  simp only [FExpr.fv_pow, FExpr.fv_mul, FExpr.fv_const, Finset.empty_union,
    BoolExpr.fv_neg, BoolExpr.fv_var, BoolExpr.fv_mul, Finset.mem_union,
    Finset.mem_singleton, or_self] at hv
  simp only [Finset.mem_insert, Finset.mem_union]
  rcases hv with rfl | hbit | hg
  · exact Or.inl rfl
  · exact Or.inr (Or.inl (BoolExpr.fv_bitEq_subset xs b hbit))
  · exact Or.inr (Or.inr hg)

private theorem fv_avgProd_subset {F : Type*} [Field F] {k : ℕ} (xs : Fin k → ℕ)
    (g : BoolExpr) (c₀ c₁ : (Fin k → Bool) → F) :
    (avgProd xs g c₀ c₁).fv ⊆ Finset.univ.image xs ∪ g.fv := by
  apply FExpr.fv_listMul_subset
  intro a ha
  simp only [List.mem_map] at ha
  rcases ha with ⟨b, _, rfl⟩
  intro v hv
  simp only [FExpr.fv_pow, FExpr.fv_const, Finset.empty_union, BoolExpr.fv_mul,
    Finset.mem_union] at hv
  rcases hv with hbit | hg
  · exact Finset.mem_union_left _ (BoolExpr.fv_bitEq_subset xs b hbit)
  · exact Finset.mem_union_right _ hg

private theorem eval_list_bitEq_prod {F : Type*} [Field F] {k : ℕ} (xs : Fin k → ℕ)
    (g : BoolExpr) (val : (Fin k → Bool) → F) (env : ℕ → Bool) :
    ∀ (l : List (Fin k → Bool)), l.Nodup →
      (l.map fun b => if ((BoolExpr.bitEq xs b).eval env && g.eval env) then val b else 1).prod =
        if g.eval env ∧ (fun i => env (xs i)) ∈ l then val (fun i => env (xs i)) else 1 := by
  intro l hnd
  induction l with
  | nil => simp
  | cons b bs ih =>
    rw [List.nodup_cons] at hnd
    rw [List.map_cons, List.prod_cons, ih hnd.2]
    cases hg : g.eval env
    · simp
    · simp only [Bool.and_true, BoolExpr.eval_bitEq, true_and]
      by_cases hEq : (fun i => env (xs i)) = b
      · have hdec : decide (∀ i, env (xs i) = b i) = true := by
          rw [decide_eq_true_iff]
          intro i
          exact congrFun hEq i
        simp [hdec, hEq, hnd.1]
      · have hdec : decide (∀ i, env (xs i) = b i) = false := by
          rw [decide_eq_false_iff_not]
          intro hall
          exact hEq (funext hall)
        simp [hdec, hEq]

private theorem eval_pairProd {F : Type*} [Field F] {k : ℕ} (xs : Fin k → ℕ)
    (y : ℕ) (g : BoolExpr) (c₀ c₁ : (Fin k → Bool) → F) (env : ℕ → Bool) :
    (pairProd xs y g c₀ c₁).eval env =
      if g.eval env then
        if env y then c₁ (fun i => env (xs i)) else c₀ (fun i => env (xs i))
      else 1 := by
  rw [pairProd, FExpr.eval_listMul, List.map_map]
  have hval (b : Fin k → Bool) :
      (FExpr.pow (.mul (.pow (.const (c₀ b)) (BoolExpr.var y).neg) (.pow (.const (c₁ b)) (.var y)))
        (.mul (BoolExpr.bitEq xs b) g)).eval env =
      if ((BoolExpr.bitEq xs b).eval env && g.eval env) then
        (if env y then c₁ b else c₀ b)
      else 1 := by
    simp only [FExpr.eval_pow, FExpr.eval_mul, FExpr.eval_const, BoolExpr.eval_mul,
      BoolExpr.eval_neg, BoolExpr.eval_var]
    cases env y <;> simp
  have hmap : ((allBitstrings k).map (FExpr.eval env ∘ fun b =>
      FExpr.pow (.mul (.pow (.const (c₀ b)) (BoolExpr.var y).neg) (.pow (.const (c₁ b)) (.var y)))
        (.mul (BoolExpr.bitEq xs b) g))) =
      ((allBitstrings k).map fun b =>
        if ((BoolExpr.bitEq xs b).eval env && g.eval env) then
          (if env y then c₁ b else c₀ b)
        else 1) := by
    apply List.map_congr_left
    intro b _
    exact hval b
  rw [hmap, eval_list_bitEq_prod xs g (fun b => if env y then c₁ b else c₀ b) env
    (allBitstrings k) (nodup_allBitstrings k)]
  simp [mem_allBitstrings]

private theorem eval_avgProd {F : Type*} [Field F] {k : ℕ} (xs : Fin k → ℕ)
    (g : BoolExpr) (c₀ c₁ : (Fin k → Bool) → F) (env : ℕ → Bool) :
    (avgProd xs g c₀ c₁).eval env =
      if g.eval env then (c₀ (fun i => env (xs i)) + c₁ (fun i => env (xs i))) / 2 else 1 := by
  rw [avgProd, FExpr.eval_listMul, List.map_map]
  have hmap : ((allBitstrings k).map (FExpr.eval env ∘ fun b =>
      FExpr.pow (.const ((c₀ b + c₁ b) / 2)) (.mul (BoolExpr.bitEq xs b) g))) =
      ((allBitstrings k).map fun b =>
        if ((BoolExpr.bitEq xs b).eval env && g.eval env) then (c₀ b + c₁ b) / 2 else 1) := by
    apply List.map_congr_left
    intro b _
    simp
  rw [hmap, eval_list_bitEq_prod xs g (fun b => (c₀ b + c₁ b) / 2) env
    (allBitstrings k) (nodup_allBitstrings k)]
  simp [mem_allBitstrings]

/-- Core inductive ortho + average elimination (`main.tex:600-606`): eliminates
internal variable `y` from `∑_y pairProd(xs, y, g, c₀, c₁) · tail |ket⟩` using
`2^k - 1` applications of Rule `(O)` and `2^k` applications of Rule `(A)`. -/
private theorem elim_pairProd {F : Type*} [Field F] (h2 : (2 : F) ≠ 0) {n : ℕ} :
    ∀ (k : ℕ) (xs : Fin k → ℕ), Function.Injective xs →
      ∀ (y : ℕ), (∀ i, xs i ≠ y) →
      ∀ (g : BoolExpr), y ∉ g.fv →
      ∀ (tail : FExpr F), y ∉ tail.fv →
      ∀ (ket : Fin n → BoolExpr), (∀ i, y ∉ (ket i).fv) →
      ∀ (c₀ c₁ : (Fin k → Bool) → F),
        FEquiv
          ⟨[y], .mul (pairProd xs y g c₀ c₁) tail, ket⟩
          ⟨[], .mul (.const 2) (.mul (avgProd xs g c₀ c₁) tail), ket⟩ := by
  intro k
  induction k with
  | zero =>
    intro xs _ y _ g hyg tail hyt ket hyk c₀ c₁
    let α := c₁ Fin.elim0
    let β := c₀ Fin.elim0
    let Ψ : MultSOP F n := ⟨[], tail, ket⟩
    have hyΨ : y ∉ Ψ.allVars := by
      rw [MultSOP.mem_allVars_iff]
      simp [Ψ, hyt, hyk]
    have hA := ruleA h2 y α β g Ψ hyg hyΨ (by simp [Ψ])
    have hlhs : FExprEquiv (.mul (pairProd xs y g c₀ c₁) tail)
        (.mul (.pow (.mul (.pow (.const α) (.var y)) (.pow (.const β) (BoolExpr.var y).neg)) g)
          tail) := by
      apply FExprEquiv.complete
      intro env
      simp only [FExpr.eval_mul, eval_pairProd, FExpr.eval_pow, FExpr.eval_const,
        BoolExpr.eval_var, BoolExpr.eval_neg]
      have helim : (fun i : Fin 0 => env (xs i)) = Fin.elim0 := funext fun i => Fin.elim0 i
      rw [helim]
      cases g.eval env <;> cases env y <;> simp [α, β]
    have hrhs : FExprEquiv (.mul (.const 2) (.mul (.pow (.const ((α + β) / 2)) g) tail))
        (.mul (.const 2) (.mul (avgProd xs g c₀ c₁) tail)) := by
      apply FExprEquiv.complete
      intro env
      simp only [FExpr.eval_mul, FExpr.eval_const, FExpr.eval_pow, eval_avgProd]
      have helim : (fun i : Fin 0 => env (xs i)) = Fin.elim0 := funext fun i => Fin.elim0 i
      rw [helim]
      cases g.eval env
      · simp
      · simp [α, β, add_comm]
    exact trans (amp_congr [y] hlhs ket) (trans hA (amp_congr [] hrhs ket))
  | succ k ih =>
    intro xs hxs y hyx g hyg tail hyt ket hyk c₀ c₁
    let x := xs (Fin.last k)
    let xs' : Fin k → ℕ := xs ∘ Fin.castSucc
    have hxs' : Function.Injective xs' := hxs.comp (Fin.castSucc_injective k)
    let c₀₀ : (Fin k → Bool) → F := fun b => c₀ (Fin.snoc b false)
    let c₀₁ : (Fin k → Bool) → F := fun b => c₀ (Fin.snoc b true)
    let c₁₀ : (Fin k → Bool) → F := fun b => c₁ (Fin.snoc b false)
    let c₁₁ : (Fin k → Bool) → F := fun b => c₁ (Fin.snoc b true)
    let used : Finset ℕ :=
      insert y (Finset.univ.image xs ∪ g.fv ∪ tail.fv ∪ Finset.univ.biUnion fun i => (ket i).fv)
    let z : ℕ := used.sup id + 1
    have hz_not : z ∉ used := fun hmem => by
      have := Finset.le_sup (f := id) hmem
      dsimp [z] at this; omega
    have hyz : y ≠ z := fun h => hz_not (by simp [used, h])
    have hyx_last : y ≠ x := Ne.symm (hyx (Fin.last k))
    have hzx_all : ∀ i, xs i ≠ z := fun i h => hz_not <| by
      simp only [used, Finset.mem_insert, Finset.mem_union]
      exact Or.inr (Or.inl (Or.inl (Or.inl (h ▸ Finset.mem_image_of_mem xs (Finset.mem_univ i)))))
    have hzx_last : z ≠ x := Ne.symm (hzx_all (Fin.last k))
    have hzg : z ∉ g.fv := fun h => hz_not <| by
      simp only [used, Finset.mem_insert, Finset.mem_union]
      exact Or.inr (Or.inl (Or.inl (Or.inr h)))
    have hzt : z ∉ tail.fv := fun h => hz_not <| by
      simp only [used, Finset.mem_insert, Finset.mem_union]
      exact Or.inr (Or.inl (Or.inr h))
    have hzk : ∀ i, z ∉ (ket i).fv := fun i h => hz_not <| by
      simp only [used, Finset.mem_insert, Finset.mem_union, Finset.mem_biUnion,
        Finset.mem_univ, true_and]
      exact Or.inr (Or.inr ⟨i, h⟩)
    let P₁ : FExpr F := pairProd xs' y g c₀₁ c₁₁
    let P₀z : FExpr F := pairProd xs' z g c₀₀ c₁₀
    have hzP₁ : z ∉ P₁.fv := by
      intro hmem
      have hsub := fv_pairProd_subset xs' y g c₀₁ c₁₁ hmem
      simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_image, Finset.mem_univ,
        true_and] at hsub
      rcases hsub with h1 | ⟨i, h2⟩ | h3
      · exact hyz h1.symm
      · exact hzx_all i.castSucc h2
      · exact hzg h3
    have hyP₀z : y ∉ P₀z.fv := by
      intro hmem
      have hsub := fv_pairProd_subset xs' z g c₀₀ c₁₀ hmem
      simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_image, Finset.mem_univ,
        true_and] at hsub
      rcases hsub with h1 | ⟨i, h2⟩ | h3
      · exact hyz h1
      · exact hyx i.castSucc h2
      · exact hyg h3
    let Ψ₀ : MultSOP F n := ⟨[], .mul (.const (2⁻¹ : F)) tail, ket⟩
    have hyΨ₀ : y ∉ Ψ₀.allVars := by
      rw [MultSOP.mem_allVars_iff]
      simp [Ψ₀, hyt, hyk]
    have hzΨ₀ : z ∉ Ψ₀.allVars := by
      rw [MultSOP.mem_allVars_iff]
      simp [Ψ₀, hzt, hzk]
    have hO := ruleO x y z P₁ P₀z Ψ₀ hyz hyx_last hzx_last (by simp [Ψ₀]) hyΨ₀ hzΨ₀
      hzP₁ hyP₀z (by simp [Ψ₀]) (by simp [Ψ₀])
    have hsnoc_eq (env : ℕ → Bool) :
        (fun i : Fin (k + 1) => env (xs i)) =
        Fin.snoc (fun i : Fin k => env (xs' i)) (env x) := by
      funext i
      cases i using Fin.lastCases with
      | last => simp [x]
      | cast j => simp [xs']
    -- Step 1: rewrite LHS into the RHS of Rule (O)
    have hstep1_amp : FExprEquiv
        (.mul (pairProd xs y g c₀ c₁) tail)
        (.mul (.const 2)
          (.mul (.mul (.pow P₁ (.var x)) (.pow (P₀z.subst z (.var y)) (BoolExpr.var x).neg))
            (.mul (.const (2⁻¹ : F)) tail))) := by
      apply FExprEquiv.complete
      intro env
      simp only [FExpr.eval_mul, FExpr.eval_const, FExpr.eval_pow, BoolExpr.eval_var,
        BoolExpr.eval_neg, FExpr.eval_subst, eval_pairProd, P₁, P₀z]
      have hxs'_upd (j : Fin k) :
          Function.update env z (env y) (xs' j) = env (xs' j) :=
        Function.update_of_ne (hzx_all j.castSucc) _ _
      have hg_upd : g.eval (Function.update env z (env y)) = g.eval env :=
        BoolExpr.eval_update_of_notMem hzg _
      rw [hg_upd, Function.update_self, hsnoc_eq env]
      have hfn : (fun i : Fin k => Function.update env z (env y) (xs' i)) =
          fun i : Fin k => env (xs' i) := funext hxs'_upd
      rw [hfn]
      have h2inv : (2 : F) * 2⁻¹ = 1 := mul_inv_cancel₀ h2
      have hmul1 (b : F) : b = 2 * (2⁻¹ * b) := by
        rw [← mul_assoc, h2inv, one_mul]
      have hmul (a b : F) : a * b = 2 * (a * (2⁻¹ * b)) := by
        calc
          a * b = (2 * 2⁻¹) * (a * b) := by rw [h2inv, one_mul]
          _ = 2 * (a * (2⁻¹ * b)) := by ring
      cases hx : env x <;> cases hg : g.eval env <;> cases hy : env y
      · simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false, one_mul]
        exact hmul1 _
      · simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false, one_mul]
        exact hmul1 _
      · simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false, one_mul, c₀₀]
        exact hmul _ _
      · simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false, one_mul, c₁₀]
        exact hmul _ _
      · simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_true, one_mul, mul_one]
        exact hmul1 _
      · simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_true, one_mul, mul_one]
        exact hmul1 _
      · simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_true, mul_one, c₀₁]
        exact hmul _ _
      · simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_true, mul_one, c₁₁]
        exact hmul _ _
    have hstep1 : FEquiv ⟨[y], .mul (pairProd xs y g c₀ c₁) tail, ket⟩
        ⟨[z, y],
         .mul (.mul (.pow P₁ (.var x)) (.pow P₀z (BoolExpr.var x).neg))
           (.mul (.const (2⁻¹ : F)) tail),
         ket⟩ :=
      trans (amp_congr [y] hstep1_amp ket)
        (trans (symm hO) (swap_bound y z [] _ ket))
    -- Step 2: eliminate y inside ∑ z using IH with g' = g * x
    let g₁ : BoolExpr := .mul g (.var x)
    let tail₁ : FExpr F := .mul (.pow P₀z (BoolExpr.var x).neg) (.mul (.const (2⁻¹ : F)) tail)
    have hstep2_amp : FExprEquiv
        (.mul (.mul (.pow P₁ (.var x)) (.pow P₀z (BoolExpr.var x).neg))
          (.mul (.const (2⁻¹ : F)) tail))
        (.mul (pairProd xs' y g₁ c₀₁ c₁₁) tail₁) := by
      apply FExprEquiv.complete
      intro env
      simp only [FExpr.eval_mul, FExpr.eval_pow, BoolExpr.eval_var, BoolExpr.eval_neg,
        eval_pairProd, P₁, g₁, tail₁, BoolExpr.eval_mul]
      cases env x <;> cases g.eval env <;> simp
    have hyg₁ : y ∉ g₁.fv := by
      simp [g₁, hyg, hyx_last]
    have hyt₁ : y ∉ tail₁.fv := by
      simp [tail₁, hyP₀z, hyx_last, hyt]
    have hIH₁ := ih xs' hxs' y (fun i => hyx i.castSucc) g₁ hyg₁ tail₁ hyt₁ ket hyk c₀₁ c₁₁
    have hstep2 : FEquiv
        ⟨[z, y],
         .mul (.mul (.pow P₁ (.var x)) (.pow P₀z (BoolExpr.var x).neg))
           (.mul (.const (2⁻¹ : F)) tail),
         ket⟩
        ⟨[z], .mul (.const 2) (.mul (avgProd xs' g₁ c₀₁ c₁₁) tail₁), ket⟩ := by
      have hw : FEquiv ⟨[z, y], .mul (pairProd xs' y g₁ c₀₁ c₁₁) tail₁, ket⟩
          ⟨[z], .mul (.const 2) (.mul (avgProd xs' g₁ c₀₁ c₁₁) tail₁), ket⟩ := by
        simpa [MultSOP.sumVar_mk] using sumVar_congr z hIH₁
      exact trans (amp_congr [z, y] hstep2_amp ket) hw
    -- Step 3: cancel 2 * 2⁻¹ and eliminate z using IH with g'' = g * ¬x
    let g₀ : BoolExpr := .mul g (BoolExpr.var x).neg
    let tail₀ : FExpr F := .mul (avgProd xs' g₁ c₀₁ c₁₁) tail
    have hstep3_amp : FExprEquiv
        (.mul (.const 2) (.mul (avgProd xs' g₁ c₀₁ c₁₁) tail₁))
        (.mul (pairProd xs' z g₀ c₀₀ c₁₀) tail₀) := by
      apply FExprEquiv.complete
      intro env
      simp only [FExpr.eval_mul, FExpr.eval_const, FExpr.eval_pow, BoolExpr.eval_var,
        BoolExpr.eval_neg, BoolExpr.eval_mul, eval_pairProd, eval_avgProd, P₀z, g₀, g₁, tail₀,
        tail₁]
      have h2inv : (2 : F) * 2⁻¹ = 1 := mul_inv_cancel₀ h2
      cases env x <;> cases g.eval env
      · simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false, Bool.and_true, Bool.and_false,
          one_mul]
        calc
          (2 : F) * (2⁻¹ * tail.eval env) = (2 * 2⁻¹) * tail.eval env := by ring
          _ = tail.eval env := by rw [h2inv, one_mul]
      · simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false, Bool.and_true, Bool.and_false,
          one_mul]
        calc
          (2 : F) * ((if env z = true then c₁₀ (fun i => env (xs' i))
              else c₀₀ (fun i => env (xs' i))) * (2⁻¹ * tail.eval env)) =
            (2 * 2⁻¹) * ((if env z = true then c₁₀ (fun i => env (xs' i))
              else c₀₀ (fun i => env (xs' i))) * tail.eval env) := by ring
          _ = (if env z = true then c₁₀ (fun i => env (xs' i))
              else c₀₀ (fun i => env (xs' i))) * tail.eval env := by rw [h2inv, one_mul]
      · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true, Bool.and_false, Bool.and_true,
          one_mul]
        calc
          (2 : F) * (2⁻¹ * tail.eval env) = (2 * 2⁻¹) * tail.eval env := by ring
          _ = tail.eval env := by rw [h2inv, one_mul]
      · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true, Bool.and_false, Bool.and_true,
          one_mul]
        calc
          (2 : F) * (((c₀₁ (fun i => env (xs' i)) + c₁₁ (fun i => env (xs' i))) / 2) *
              (2⁻¹ * tail.eval env)) =
            (2 * 2⁻¹) * (((c₀₁ (fun i => env (xs' i)) + c₁₁ (fun i => env (xs' i))) / 2) *
              tail.eval env) := by ring
          _ = ((c₀₁ (fun i => env (xs' i)) + c₁₁ (fun i => env (xs' i))) / 2) *
              tail.eval env := by rw [h2inv, one_mul]
    have hzg₀ : z ∉ g₀.fv := by
      simp [g₀, hzg, hzx_last]
    have hzg₁ : z ∉ g₁.fv := by
      simp [g₁, hzg, hzx_last]
    have hzt₀ : z ∉ tail₀.fv := by
      intro hmem
      simp only [tail₀, FExpr.fv_mul, Finset.mem_union] at hmem
      rcases hmem with havg | ht
      · have hsub := fv_avgProd_subset xs' g₁ c₀₁ c₁₁ havg
        simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at hsub
        rcases hsub with ⟨i, hi⟩ | hg1
        · exact hzx_all i.castSucc hi
        · exact hzg₁ hg1
      · exact hzt ht
    have hIH₀ := ih xs' hxs' z (fun i => hzx_all i.castSucc) g₀ hzg₀ tail₀ hzt₀ ket hzk c₀₀ c₁₀
    -- Step 4: combine the two avgProds back into avgProd xs g c₀ c₁
    have hstep4_amp : FExprEquiv
        (.mul (.const 2) (.mul (avgProd xs' g₀ c₀₀ c₁₀) tail₀))
        (.mul (.const 2) (.mul (avgProd xs g c₀ c₁) tail)) := by
      apply FExprEquiv.complete
      intro env
      simp only [FExpr.eval_mul, FExpr.eval_const, eval_avgProd, g₀, g₁, tail₀,
        BoolExpr.eval_mul, BoolExpr.eval_var, BoolExpr.eval_neg]
      rw [hsnoc_eq env]
      cases env x <;> cases g.eval env <;> simp [c₀₀, c₀₁, c₁₀, c₁₁]
    exact trans hstep1 (trans hstep2 (trans (amp_congr [z] hstep3_amp ket)
      (trans hIH₀ (amp_congr [] hstep4_amp ket))))

/-- Eliminating all internal bound variables `ws` from `⟨ws, a, ket⟩` using
`fexpr_normalization` and `elim_pairProd` (`main.tex:613-618`). -/
private theorem elim_internal_vars_mult {F : Type*} [Field F] (h2 : (2 : F) ≠ 0) {n : ℕ}
    (ws : List ℕ) :
    ∀ {k : ℕ} (xs : Fin k → ℕ), Function.Injective xs →
      (∀ w ∈ ws, ∀ i, xs i ≠ w) →
      ∀ (a : FExpr F) (ket : Fin n → BoolExpr),
        (∀ w ∈ ws, ∀ i, w ∉ (ket i).fv) →
        a.fv ⊆ Finset.univ.image xs ∪ ws.toFinset →
        ∃ coeff : (Fin k → Bool) → F,
          FEquiv ⟨ws, a, ket⟩ ⟨[], FExpr.normalForm xs coeff, ket⟩ := by
  induction ws with
  | nil =>
    intro k xs hxs _ a ket _ ha
    simp only [List.toFinset_nil, Finset.union_empty] at ha
    rcases FExprEquiv.fexpr_normalization xs hxs a ha with ⟨coeff, hcoeff⟩
    exact ⟨coeff, amp_congr [] hcoeff ket⟩
  | cons w ws ih =>
    intro k xs hxs hxs_ws a ket hwk ha
    have hwk' : ∀ u ∈ ws, ∀ i, u ∉ (ket i).fv :=
      fun u hu => hwk u (List.mem_cons_of_mem w hu)
    have hxs_ws' : ∀ u ∈ ws, ∀ i, xs i ≠ u :=
      fun u hu => hxs_ws u (List.mem_cons_of_mem w hu)
    by_cases hwws : w ∈ ws
    · have ha' : a.fv ⊆ Finset.univ.image xs ∪ ws.toFinset := by
        intro v hv
        have hmem := ha hv
        simp only [Finset.mem_union, List.mem_toFinset, List.mem_cons] at hmem ⊢
        rcases hmem with h1 | rfl | h2
        · exact Or.inl h1
        · exact Or.inr hwws
        · exact Or.inr h2
      rcases ih xs hxs hxs_ws' a ket hwk' ha' with ⟨coeff, hcoeff⟩
      have hwrap : FEquiv ⟨w :: ws, a, ket⟩ ⟨[w], FExpr.normalForm xs coeff, ket⟩ := by
        simpa [MultSOP.sumVar_mk] using sumVar_congr w hcoeff
      have hamp1 : FExprEquiv (FExpr.normalForm xs coeff)
          (.mul (pairProd xs w .one coeff coeff) (.const 1)) := by
        apply FExprEquiv.complete
        intro env
        simp only [FExpr.eval_normalForm, FExpr.eval_mul, eval_pairProd, BoolExpr.eval_one,
          ↓reduceIte, FExpr.eval_const, mul_one]
        cases env w <;> rfl
      have helim := elim_pairProd h2 k xs hxs w (hxs_ws w List.mem_cons_self) .one (by simp)
        (.const 1) (by simp) ket (hwk w List.mem_cons_self) coeff coeff
      have hamp2 : FExprEquiv (.mul (.const 2) (.mul (avgProd xs .one coeff coeff) (.const 1)))
          (FExpr.normalForm xs (fun b => coeff b + coeff b)) := by
        apply FExprEquiv.complete
        intro env
        simp only [FExpr.eval_mul, FExpr.eval_const, eval_avgProd, BoolExpr.eval_one, ↓reduceIte,
          mul_one, FExpr.eval_normalForm]
        exact mul_div_cancel₀ _ h2
      exact ⟨fun b => coeff b + coeff b,
        trans hwrap (trans (amp_congr [w] hamp1 ket) (trans helim (amp_congr [] hamp2 ket)))⟩
    · let xs' : Fin (k + 1) → ℕ := Fin.snoc xs w
      have hxs'_inj : Function.Injective xs' := by
        intro i j hij
        cases i using Fin.lastCases with
        | last =>
          cases j using Fin.lastCases with
          | last => rfl
          | cast j =>
            simp only [xs', Fin.snoc_last, Fin.snoc_castSucc] at hij
            exact (hxs_ws w List.mem_cons_self j hij.symm).elim
        | cast i =>
          cases j using Fin.lastCases with
          | last =>
            simp only [xs', Fin.snoc_last, Fin.snoc_castSucc] at hij
            exact (hxs_ws w List.mem_cons_self i hij).elim
          | cast j =>
            simp only [xs', Fin.snoc_castSucc] at hij
            exact congrArg Fin.castSucc (hxs hij)
      have hxs'_ws : ∀ u ∈ ws, ∀ j, xs' j ≠ u := by
        intro u hu j
        cases j using Fin.lastCases with
        | last =>
          simp only [xs', Fin.snoc_last]
          intro heq
          exact hwws (heq ▸ hu)
        | cast i =>
          simp only [xs', Fin.snoc_castSucc]
          exact hxs_ws' u hu i
      have ha' : a.fv ⊆ Finset.univ.image xs' ∪ ws.toFinset := by
        intro v hv
        have hmem := ha hv
        simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and,
          List.mem_toFinset, List.mem_cons] at hmem ⊢
        rcases hmem with ⟨i, rfl⟩ | rfl | hws_mem
        · exact Or.inl ⟨i.castSucc, by simp [xs']⟩
        · exact Or.inl ⟨Fin.last k, by simp [xs']⟩
        · exact Or.inr hws_mem
      rcases ih xs' hxs'_inj hxs'_ws a ket hwk' ha' with ⟨coeff', hcoeff'⟩
      have hwrap : FEquiv ⟨w :: ws, a, ket⟩ ⟨[w], FExpr.normalForm xs' coeff', ket⟩ := by
        simpa [MultSOP.sumVar_mk] using sumVar_congr w hcoeff'
      let c₀ : (Fin k → Bool) → F := fun b => coeff' (Fin.snoc b false)
      let c₁ : (Fin k → Bool) → F := fun b => coeff' (Fin.snoc b true)
      have hamp1 : FExprEquiv (FExpr.normalForm xs' coeff')
          (.mul (pairProd xs w .one c₀ c₁) (.const 1)) := by
        apply FExprEquiv.complete
        intro env
        simp only [FExpr.eval_normalForm, FExpr.eval_mul, eval_pairProd, BoolExpr.eval_one,
          ↓reduceIte, FExpr.eval_const, mul_one]
        have hsn : (fun j : Fin (k + 1) => env (xs' j)) =
            Fin.snoc (fun i : Fin k => env (xs i)) (env w) := by
          funext j
          cases j using Fin.lastCases with
          | last => simp [xs']
          | cast i => simp [xs']
        rw [hsn]
        cases env w <;> rfl
      have helim := elim_pairProd h2 k xs hxs w (hxs_ws w List.mem_cons_self) .one (by simp)
        (.const 1) (by simp) ket (hwk w List.mem_cons_self) c₀ c₁
      have hamp2 : FExprEquiv (.mul (.const 2) (.mul (avgProd xs .one c₀ c₁) (.const 1)))
          (FExpr.normalForm xs (fun b => c₀ b + c₁ b)) := by
        apply FExprEquiv.complete
        intro env
        simp only [FExpr.eval_mul, FExpr.eval_const, eval_avgProd, BoolExpr.eval_one, ↓reduceIte,
          mul_one, FExpr.eval_normalForm]
        exact mul_div_cancel₀ _ h2
      exact ⟨fun b => c₀ b + c₁ b,
        trans hwrap (trans (amp_congr [w] hamp1 ket) (trans helim (amp_congr [] hamp2 ket)))⟩

/-- Replacing one ket coordinate `ket i` by a fresh variable `z` using Rule `(H)` in `FEquiv`. -/
private theorem replace_ket_coord {F : Type*} [Field F] (h2 : (2 : F) ≠ 0) {n : ℕ}
    (a : FExpr F) (ket : Fin n → BoolExpr) (i : Fin n) (z y : ℕ)
    (hzy : z ≠ y) (hza : z ∉ a.fv) (hzk : ∀ j, z ∉ (ket j).fv)
    (hya : y ∉ a.fv) (hyk : ∀ j, y ∉ (ket j).fv) :
    FEquiv ⟨[], a, ket⟩
      ⟨[z, y],
       .mul (.pow (.const (-1)) (.mul (.var y) (.xor (.var z) (ket i))))
         (.mul (.const (2⁻¹ : F)) a),
       Function.update ket i (.var z)⟩ := by
  let Ψ : MultSOP F n := ⟨[], .mul (.const (2⁻¹ : F)) a, Function.update ket i (.var z)⟩
  have hyΨ : y ∉ Ψ.allVars := by
    rw [MultSOP.mem_allVars_iff]
    simp only [Ψ, FExpr.fv_mul, FExpr.fv_const, Finset.empty_union, List.not_mem_nil, or_false,
      not_or, not_exists]
    refine ⟨hya, fun j => ?_⟩
    by_cases hji : j = i
    · subst hji; simp [hzy.symm]
    · simp [Function.update_of_ne hji, hyk j]
  have hH := ruleH z y (ket i) Ψ hzy (hzk i) (hyk i) hyΨ (by simp [Ψ]) (by simp [Ψ])
  have hket_eq : (fun j => (Ψ.ket j).subst z (ket i)) = ket := by
    funext j
    by_cases hji : j = i
    · subst hji; simp [Ψ]
    · simp only [Ψ, Function.update_of_ne hji]
      exact BoolExpr.subst_of_notMem (hzk j) (ket i)
  have hamp_eq : FExprEquiv (.mul (.const 2) (Ψ.amp.subst z (ket i))) a := by
    apply FExprEquiv.complete
    intro env
    simp only [Ψ, FExpr.subst_mul, FExpr.subst_const, FExpr.subst_of_notMem hza,
      FExpr.eval_mul, FExpr.eval_const]
    rw [← mul_assoc, mul_inv_cancel₀ h2, one_mul]
  have hrhs : FEquiv ⟨[], .mul (.const 2) (Ψ.amp.subst z (ket i)),
      fun j => (Ψ.ket j).subst z (ket i)⟩ ⟨[], a, ket⟩ := by
    rw [hket_eq]
    exact amp_congr [] hamp_eq ket
  exact trans (symm hrhs) (symm hH)

/-- Eliminating all output ket expressions in `FEquiv` via `n` applications of Rule `(H)`. -/
private theorem elim_ket_exprs {F : Type*} [Field F] (h2 : (2 : F) ≠ 0) {n : ℕ}
    (a : FExpr F) (ket : Fin n → BoolExpr) (M : ℕ)
    (hMa : ∀ v ∈ a.fv, v < M) (hMk : ∀ i v, v ∈ (ket i).fv → v < M) :
    ∃ (ws : List ℕ) (a' : FExpr F),
      (∀ w ∈ ws, M + n ≤ w) ∧
      a'.fv ⊆ a.fv ∪ (Finset.univ.biUnion fun i => (ket i).fv) ∪
        ((List.finRange n).map (fun i => M + i.val)).toFinset ∪ ws.toFinset ∧
      FEquiv ⟨[], a, ket⟩
        ⟨((List.finRange n).map fun i => M + i.val) ++ ws, a', fun i => .var (M + i.val)⟩ := by
  suffices ∀ (k : ℕ) (hk : k ≤ n),
      ∃ (ws : List ℕ) (a' : FExpr F),
        (∀ w ∈ ws, M + n ≤ w ∧ w < M + n + k) ∧
        a'.fv ⊆ a.fv ∪ (Finset.univ.biUnion fun i => (ket i).fv) ∪
          ((List.finRange k).map (fun i => M + i.val)).toFinset ∪ ws.toFinset ∧
        FEquiv ⟨[], a, ket⟩
          ⟨((List.finRange k).map fun i => M + i.val) ++ ws, a',
           fun i : Fin n => if i.val < k then .var (M + i.val) else ket i⟩ by
    rcases this n le_rfl with ⟨ws, a', hws, hfv, heq⟩
    have hket_eq : (fun i : Fin n => if i.val < n then BoolExpr.var (M + i.val) else ket i) =
        (fun i : Fin n => .var (M + i.val)) := by
      funext i; simp [i.isLt]
    rw [hket_eq] at heq
    exact ⟨ws, a', fun w hw => (hws w hw).1, hfv, heq⟩
  intro k
  induction k with
  | zero =>
    intro _
    refine ⟨[], a, by simp, by intro v hv; simp [hv], ?_⟩
    have hket0 :
        (fun i : Fin n => if i.val < 0 then BoolExpr.var (M + i.val) else ket i) = ket := by
      funext i; simp
    rw [hket0]
    exact refl _
  | succ k ih =>
    intro hk
    rcases ih (Nat.le_of_succ_le hk) with ⟨ws, a', hws, hfv, heq⟩
    let idx : Fin n := ⟨k, hk⟩
    let z := M + k
    let y := M + n + k
    let ketk : Fin n → BoolExpr :=
      fun i => if i.val < k then .var (M + i.val) else ket i
    have hzy : z ≠ y := by dsimp [z, y]; omega
    have hv_lt (v : ℕ) (hv : v ∈ a'.fv) : v ≠ z ∧ v ≠ y := by
      have hmem := hfv hv
      simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and,
        List.mem_toFinset, List.mem_map, List.mem_finRange] at hmem
      rcases hmem with ((h1 | ⟨j, h2'⟩) | ⟨j, hj⟩) | h3
      · have := hMa v h1; constructor <;> dsimp [z, y] <;> omega
      · have := hMk j v h2'; constructor <;> dsimp [z, y] <;> omega
      · subst hj; constructor <;> dsimp [z, y] <;> omega
      · have := hws v h3; constructor <;> dsimp [z, y] <;> omega
    have hza' : z ∉ a'.fv := fun h => (hv_lt z h).1 rfl
    have hya' : y ∉ a'.fv := fun h => (hv_lt y h).2 rfl
    have hzk : ∀ j, z ∉ (ketk j).fv := by
      intro j hj
      dsimp only [ketk] at hj
      split_ifs at hj with hjk
      · simp only [BoolExpr.fv_var, Finset.mem_singleton] at hj
        dsimp [z] at hj; omega
      · have := hMk j z hj; dsimp [z] at this; omega
    have hyk : ∀ j, y ∉ (ketk j).fv := by
      intro j hj
      dsimp only [ketk] at hj
      split_ifs at hj with hjk
      · simp only [BoolExpr.fv_var, Finset.mem_singleton] at hj
        dsimp [y] at hj; omega
      · have := hMk j y hj; dsimp [y] at this; omega
    have hstep := replace_ket_coord h2 a' ketk idx z y hzy hza' hzk hya' hyk
    have hket_upd : Function.update ketk idx (.var z) =
        fun i : Fin n => if i.val < k + 1 then .var (M + i.val) else ket i := by
      funext i
      by_cases hi : i = idx
      · subst hi; simp [idx, z]
      · rw [Function.update_of_ne hi]
        have hne : i.val ≠ k := fun h => hi (Fin.ext h)
        dsimp only [ketk]
        by_cases hlt : i.val < k
        · have hlt' : i.val < k + 1 := by omega
          simp [hlt, hlt']
        · have hlt' : ¬(i.val < k + 1) := by omega
          simp [hlt, hlt']
    rw [hket_upd] at hstep
    let a'' : FExpr F :=
      .mul (.pow (.const (-1)) (.mul (.var y) (.xor (.var z) (ketk idx))))
        (.mul (.const (2⁻¹ : F)) a')
    have hwrapped : FEquiv
        ⟨((List.finRange k).map fun i => M + i.val) ++ ws, a', ketk⟩
        ⟨(((List.finRange k).map fun i => M + i.val) ++ ws) ++ [z, y], a'',
         fun i : Fin n => if i.val < k + 1 then .var (M + i.val) else ket i⟩ := by
      simpa using sumVars_congr (((List.finRange k).map fun i => M + i.val) ++ ws) hstep
    have hperm :
        ((((List.finRange k).map fun i => M + i.val) ++ ws) ++ [z, y]).Perm
        (((List.finRange (k + 1)).map fun i => M + i.val) ++ (y :: ws)) := by
      rw [List.finRange_succ_last, List.map_append, List.map_singleton, List.map_map]
      have hcast :
          ((fun i : Fin (k + 1) => M + i.val) ∘ Fin.castSucc) = fun i : Fin k => M + i.val :=
        rfl
      rw [hcast]
      have hlast : M + (Fin.last k).val = z := rfl
      rw [hlast, List.append_assoc, List.append_assoc]
      apply List.Perm.append_left
      exact List.perm_append_comm (l₁ := ws) (l₂ := [z, y])
    refine ⟨y :: ws, a'', ?_, ?_, trans heq (trans hwrapped (perm_bound hperm _ _))⟩
    · intro w hw
      simp only [List.mem_cons] at hw
      rcases hw with rfl | hw
      · dsimp [y]; omega
      · have := hws w hw; omega
    · intro v hv
      simp only [a'', FExpr.fv_mul, FExpr.fv_pow, FExpr.fv_const, Finset.empty_union,
        BoolExpr.fv_mul, BoolExpr.fv_var, BoolExpr.fv_xor, Finset.mem_union,
        Finset.mem_singleton] at hv
      have hketk_idx : ketk idx = ket idx := by simp [ketk, idx]
      rw [hketk_idx] at hv
      simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and,
        List.mem_toFinset, List.mem_map, List.mem_finRange, List.mem_cons]
      rcases hv with (rfl | rfl | hki) | ha'
      · exact Or.inr (Or.inl rfl)
      · exact Or.inl (Or.inr ⟨⟨k, Nat.lt_succ_self k⟩, rfl⟩)
      · exact Or.inl (Or.inl (Or.inr ⟨idx, hki⟩))
      · have hm := hfv ha'
        simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and,
          List.mem_toFinset, List.mem_map, List.mem_finRange] at hm
        rcases hm with ((h1 | h2') | ⟨j, rfl⟩) | h3
        · exact Or.inl (Or.inl (Or.inl h1))
        · exact Or.inl (Or.inl (Or.inr h2'))
        · exact Or.inl (Or.inr ⟨j.castSucc, rfl⟩)
        · exact Or.inr (Or.inr h3)

/-- Alpha-renaming a multiplicative normal form from `M + i` (`n ≤ M`) to `0, ..., n - 1`. -/
private theorem rename_normalForm {F : Type*} [Field F] {n : ℕ} (M : ℕ) (hM : n ≤ M)
    (coeff : (Fin n → Bool) → F) :
    FEquiv (MultSOP.normalFormWith (fun i : Fin n => M + i.val) coeff)
      (MultSOP.normalForm coeff) := by
  suffices ∀ (k : ℕ) (hk : k ≤ n),
      FEquiv
        (MultSOP.normalFormWith (fun i : Fin n => M + i.val) coeff)
        (MultSOP.normalFormWith
          (fun i : Fin n => if i.val < k then i.val else M + i.val) coeff) by
    have h := this n le_rfl
    have heq : (fun i : Fin n => if i.val < n then i.val else M + i.val) = Fin.val := by
      funext i; simp [i.isLt]
    rw [heq] at h
    rwa [MultSOP.normalForm_eq_normalFormWith]
  intro k
  induction k with
  | zero =>
    intro _
    have heq : (fun i : Fin n => if i.val < 0 then i.val else M + i.val) =
        fun i : Fin n => M + i.val := by
      funext i; simp
    rw [heq]
    exact refl _
  | succ k ih =>
    intro hk
    let prev : Fin n → ℕ := fun i => if i.val < k then i.val else M + i.val
    let next : Fin n → ℕ := fun i => if i.val < k + 1 then i.val else M + i.val
    let idx : Fin n := ⟨k, hk⟩
    have hprev_inj : Function.Injective prev := by
      intro i j hij
      dsimp only [prev] at hij
      split_ifs at hij with hi hj hj
      · exact Fin.ext hij
      · omega
      · omega
      · exact Fin.ext (Nat.add_left_cancel hij)
    let rest : List (Fin n) := (List.finRange n).erase idx
    have hperm_idx : (List.finRange n).Perm (idx :: rest) :=
      List.perm_cons_erase (List.mem_finRange idx)
    have hprev_idx : prev idx = M + k := by simp [prev, idx]
    have hnext_idx : next idx = k := by simp [next, idx]
    have hrest_eq : ∀ j ∈ rest, prev j = next j := by
      intro j hj
      have hjne : j ≠ idx := by
        intro heq
        subst heq
        exact (List.nodup_finRange n).not_mem_erase hj
      have hvalne : j.val ≠ k := fun h => hjne (Fin.ext h)
      dsimp only [prev, next]
      by_cases hlt : j.val < k
      · have hlt' : j.val < k + 1 := by omega
        simp [hlt, hlt']
      · have hlt' : ¬(j.val < k + 1) := by omega
        simp [hlt, hlt']
    have hrest_map : rest.map prev = rest.map next := List.map_congr_left hrest_eq
    have hnot_mk : M + k ∉ rest.map prev := by
      intro hmem
      rw [List.mem_map] at hmem
      rcases hmem with ⟨j, hj, hjeq⟩
      have hji : j = idx := hprev_inj (hjeq.trans hprev_idx.symm)
      subst hji
      exact (List.nodup_finRange n).not_mem_erase hj
    have hk_not_prev : ∀ j : Fin n, prev j ≠ k := by
      intro j
      dsimp only [prev]
      split_ifs with hlt <;> omega
    have hk_not_all :
        k ∉ (MultSOP.mk (rest.map prev) (FExpr.normalForm prev coeff)
          (fun i => .var (prev i))).allVars := by
      rw [MultSOP.mem_allVars_iff]
      simp only [BoolExpr.fv_var, Finset.mem_singleton, List.mem_map, not_or, not_exists]
      refine ⟨?_, fun j heq => hk_not_prev j heq.symm, fun j hj => hk_not_prev j hj.2⟩
      intro hmem
      have := FExpr.fv_normalForm_subset prev coeff hmem
      simp only [Finset.mem_image, Finset.mem_univ, true_and] at this
      rcases this with ⟨j, hj⟩
      exact hk_not_prev j hj
    have hnf_prev : MultSOP.normalFormWith prev coeff =
        ⟨(List.finRange n).map prev, FExpr.normalForm prev coeff, fun i => .var (prev i)⟩ := by
      ext <;> simp
    have hnf_next : MultSOP.normalFormWith next coeff =
        ⟨(List.finRange n).map next, FExpr.normalForm next coeff, fun i => .var (next i)⟩ := by
      ext <;> simp
    have hstep1 : FEquiv (MultSOP.normalFormWith prev coeff)
        ⟨(M + k) :: rest.map prev, FExpr.normalForm prev coeff, fun i => .var (prev i)⟩ := by
      rw [hnf_prev]
      have hp : ((List.finRange n).map prev).Perm ((M + k) :: rest.map prev) := by
        simpa [hprev_idx] using hperm_idx.map prev
      exact perm_bound hp _ _
    have hstep2 := alpha_rename (M + k) k (rest.map prev) (FExpr.normalForm prev coeff)
      (fun i => .var (prev i)) hnot_mk hk_not_all
    have hket_subst : (fun i : Fin n => (BoolExpr.var (prev i)).subst (M + k) (.var k)) =
        fun i : Fin n => .var (next i) := by
      funext i
      by_cases hi : i = idx
      · subst hi; simp [hprev_idx, hnext_idx]
      · have hne : prev i ≠ M + k := fun heq => hi (hprev_inj (heq.trans hprev_idx.symm))
        have hvalne : i.val ≠ k := fun h => hi (Fin.ext h)
        have hpn : prev i = next i := by
          dsimp only [prev, next]
          by_cases hlt : i.val < k
          · have hlt' : i.val < k + 1 := by omega
            simp [hlt, hlt']
          · have hlt' : ¬(i.val < k + 1) := by omega
            simp [hlt, hlt']
        rw [BoolExpr.subst_var_ne hne, hpn]
    have hamp_subst :
        FExprEquiv ((FExpr.normalForm prev coeff).subst (M + k) (.var k))
          (FExpr.normalForm next coeff) := by
      apply FExprEquiv.complete
      intro env
      rw [FExpr.eval_subst, FExpr.eval_normalForm, FExpr.eval_normalForm]
      congr 1
      funext i
      by_cases hi : i = idx
      · subst hi; simp [hprev_idx, hnext_idx]
      · have hne : prev i ≠ M + k := fun heq => hi (hprev_inj (heq.trans hprev_idx.symm))
        have hvalne : i.val ≠ k := fun h => hi (Fin.ext h)
        have hpn : prev i = next i := by
          dsimp only [prev, next]
          by_cases hlt : i.val < k
          · have hlt' : i.val < k + 1 := by omega
            simp [hlt, hlt']
          · have hlt' : ¬(i.val < k + 1) := by omega
            simp [hlt, hlt']
        rw [BoolExpr.eval_var, Function.update_of_ne hne, hpn]
    have hstep3 :
        FEquiv ⟨k :: rest.map prev, (FExpr.normalForm prev coeff).subst (M + k) (.var k),
            fun i => (BoolExpr.var (prev i)).subst (M + k) (.var k)⟩
          ⟨k :: rest.map next, FExpr.normalForm next coeff, fun i => .var (next i)⟩ := by
      rw [hrest_map, hket_subst]
      exact amp_congr _ hamp_subst _
    have hstep4 :
        FEquiv ⟨k :: rest.map next, FExpr.normalForm next coeff, fun i => .var (next i)⟩
          (MultSOP.normalFormWith next coeff) := by
      rw [hnf_next]
      have hp : (k :: rest.map next).Perm ((List.finRange n).map next) := by
        simpa [hnext_idx] using (hperm_idx.symm).map next
      exact perm_bound hp _ _
    exact trans (ih (Nat.le_of_succ_le hk)) (trans hstep1 (trans hstep2 (trans hstep3 hstep4)))

/-- Normalization of a closed multiplicative sum-over-paths to its canonical normal
form in `FEquiv` over any field `F` with `(2 : F) ≠ 0` (`main.tex:612-618`). -/
theorem to_normalForm {F : Type*} [Field F] (h2 : (2 : F) ≠ 0) {n : ℕ}
    (Ψ : MultSOP F n) (hΨ : Ψ.IsClosed) :
    FEquiv Ψ (MultSOP.normalForm Ψ.denote) := by
  let M : ℕ := Ψ.allVars.sup id + 1 + n
  have hM_gt : ∀ v ∈ Ψ.allVars, v < M := by
    intro v hv
    have hle : v ≤ Ψ.allVars.sup id := Finset.le_sup (f := id) hv
    dsimp [M]; omega
  have hMa : ∀ v ∈ Ψ.amp.fv, v < M := fun v hv =>
    hM_gt v (MultSOP.mem_allVars_iff.mpr (Or.inl hv))
  have hMk : ∀ i v, v ∈ (Ψ.ket i).fv → v < M := fun i v hv =>
    hM_gt v (MultSOP.mem_allVars_iff.mpr (Or.inr (Or.inl ⟨i, hv⟩)))
  rcases elim_ket_exprs h2 Ψ.amp Ψ.ket M hMa hMk with ⟨ws, a₁, hws, ha₁, heq₁⟩
  let zVars : Fin n → ℕ := fun i => M + i.val
  let zs : List ℕ := (List.finRange n).map zVars
  have hz_inj : Function.Injective zVars := fun i j h => Fin.ext (Nat.add_left_cancel h)
  have hwrap₁ : FEquiv Ψ ⟨Ψ.boundVars ++ (zs ++ ws), a₁, fun i => .var (zVars i)⟩ := by
    simpa [zs, zVars] using sumVars_congr Ψ.boundVars heq₁
  have hperm : (Ψ.boundVars ++ (zs ++ ws)).Perm (zs ++ (Ψ.boundVars ++ ws)) := by
    rw [← List.append_assoc, ← List.append_assoc]
    exact List.Perm.append_right ws List.perm_append_comm
  have hstep₂ : FEquiv ⟨Ψ.boundVars ++ (zs ++ ws), a₁, fun i => .var (zVars i)⟩
      ⟨zs ++ (Ψ.boundVars ++ ws), a₁, fun i => .var (zVars i)⟩ :=
    perm_bound hperm _ _
  have hz_disj : ∀ w ∈ Ψ.boundVars ++ ws, ∀ i : Fin n, zVars i ≠ w := by
    intro w hw i heq
    subst heq
    rw [List.mem_append] at hw
    rcases hw with hb | hws_mem
    · have := hM_gt (zVars i) (MultSOP.mem_allVars_iff.mpr (Or.inr (Or.inr hb)))
      dsimp [zVars] at this; omega
    · have := hws (zVars i) hws_mem
      dsimp [zVars] at this; omega
  have hdisj_ket : ∀ w ∈ Ψ.boundVars ++ ws, ∀ i : Fin n, w ∉ (BoolExpr.var (zVars i)).fv := by
    intro w hw i hmem
    simp only [BoolExpr.fv_var, Finset.mem_singleton] at hmem
    exact hz_disj w hw i hmem.symm
  have ha₁_sub : a₁.fv ⊆ Finset.univ.image zVars ∪ (Ψ.boundVars ++ ws).toFinset := by
    intro v hv
    have hmem := ha₁ hv
    simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and,
      List.mem_toFinset, List.mem_map, List.mem_finRange, List.mem_append] at hmem ⊢
    rcases hmem with ((hamp | ⟨i, hket⟩) | ⟨i, rfl⟩) | hws_mem
    · exact Or.inr (Or.inl (MultSOP.isClosed_iff.mp hΨ v (Or.inl hamp)))
    · exact Or.inr (Or.inl (MultSOP.isClosed_iff.mp hΨ v (Or.inr ⟨i, hket⟩)))
    · exact Or.inl (Finset.mem_image_of_mem zVars (Finset.mem_univ i))
    · exact Or.inr (Or.inr hws_mem)
  rcases elim_internal_vars_mult h2 (Ψ.boundVars ++ ws) zVars hz_inj hz_disj a₁
      (fun i => .var (zVars i)) hdisj_ket ha₁_sub with ⟨coeff, hcoeff⟩
  have hnf_z : MultSOP.normalFormWith zVars coeff =
      ⟨zs, FExpr.normalForm zVars coeff, fun i => .var (zVars i)⟩ := by
    ext <;> simp [zs]
  have hstep₃ : FEquiv ⟨zs ++ (Ψ.boundVars ++ ws), a₁, fun i => .var (zVars i)⟩
      (MultSOP.normalFormWith zVars coeff) := by
    rw [hnf_z]
    simpa using sumVars_congr zs hcoeff
  have hstep₄ : FEquiv (MultSOP.normalFormWith zVars coeff) (MultSOP.normalForm coeff) :=
    rename_normalForm M (by dsimp [M]; omega) coeff
  have hfull : FEquiv Ψ (MultSOP.normalForm coeff) :=
    trans hwrap₁ (trans hstep₂ (trans hstep₃ hstep₄))
  have hden : Ψ.denote = coeff := by
    have := hfull.sound_denote
    rwa [MultSOP.denote_normalForm] at this
  rwa [← hden] at hfull

end FEquiv

/-- **Theorem 4.3 (`thm:complete2`, `main.tex:609-618`)** (with sharp hypothesis
`(2 : F) ≠ 0`): over any field `F` of characteristic different from `2`, `FEquiv`
is complete for closed multiplicative sums. -/
theorem multiplicative_complete {F : Type*} [Field F] (h2 : (2 : F) ≠ 0) {n : ℕ}
    {Ψ Φ : MultSOP F n} (hΨ : Ψ.IsClosed) (hΦ : Φ.IsClosed)
    (heq : Ψ.denote = Φ.denote) : FEquiv Ψ Φ := by
  have h1 := FEquiv.to_normalForm h2 Ψ hΨ
  have h2' := FEquiv.to_normalForm h2 Φ hΦ
  rw [heq] at h1
  exact FEquiv.trans h1 (FEquiv.symm h2')

/-! ### Characteristic-2 counterexamples (`## Formalization Notes`) -/

/-- Counterexample to the unguarded literal Rule `(A)` (`main.tex:571`) over any
field `F` of characteristic `2`: taking `α = 1`, `β = 0`, `f = 1`, `Ψ = 1 |0⟩`,
the LHS sums to `(1 + 0) |0⟩ = 1 |0⟩`, whereas for EVERY scalar `c ∈ F` (including
totalized `(1 + 0) / 2 = 0`), the RHS `2 · c^1 |0⟩` evaluates to `0`. -/
theorem literal_ruleA_unsound_char_two {F : Type*} [Field F] (h2 : (2 : F) = 0) (c : F) :
    (MultSOP.mk [0]
        (.pow (.mul (.pow (.const (1 : F)) (.var 0)) (.pow (.const (0 : F)) (BoolExpr.var 0).neg))
          .one)
        (fun _ : Fin 1 => .zero)).denote ≠
      (MultSOP.mk []
        (.mul (.const (2 : F)) (.pow (.const c) .one))
        (fun _ : Fin 1 => .zero)).denote := by
  intro heq
  have h0 := congrFun heq (fun _ => false)
  have hlhs : (MultSOP.mk [0]
      (.pow (.mul (.pow (.const (1 : F)) (.var 0)) (.pow (.const (0 : F)) (BoolExpr.var 0).neg))
        .one)
      (fun _ : Fin 1 => .zero)).denote (fun _ => false) = 1 := by
    rw [← MultSOP.denote_toUnbalancedSOP, UnbalancedSOP.denote_eq_eval,
      UnbalancedSOP.eval_eq_evalAux]
    simp [UnbalancedSOP.evalAux_cons, UnbalancedSOP.evalAux_nil]
  have hrhs : (MultSOP.mk []
      (.mul (.const (2 : F)) (.pow (.const c) .one))
      (fun _ : Fin 1 => .zero)).denote (fun _ => false) = 0 := by
    simp [h2]
  rw [hlhs, hrhs] at h0
  exact one_ne_zero h0

private def totalAmpMultAux {F : Type*} [Field F] : List ℕ → FExpr F → (ℕ → Bool) → F
  | [], amp, env => amp.eval env
  | y :: ys, amp, env =>
      totalAmpMultAux ys amp (Function.update env y false) +
      totalAmpMultAux ys amp (Function.update env y true)

private theorem totalAmpMultAux_congr {F : Type*} [Field F] (ys : List ℕ) (amp : FExpr F)
    {env₁ env₂ : ℕ → Bool} (h : ∀ v ∈ amp.fv \ ys.toFinset, env₁ v = env₂ v) :
    totalAmpMultAux ys amp env₁ = totalAmpMultAux ys amp env₂ := by
  induction ys generalizing env₁ env₂ with
  | nil => exact FExpr.eval_congr fun v hv => h v (by simp [hv])
  | cons y ys ih =>
    simp only [totalAmpMultAux]
    have hupd (c : Bool) : ∀ v ∈ amp.fv \ ys.toFinset,
        Function.update env₁ y c v = Function.update env₂ y c v := by
      intro v hv
      by_cases hvy : v = y
      · subst hvy; simp
      · simp only [Function.update_of_ne hvy]
        apply h
        simp only [Finset.mem_sdiff, List.mem_toFinset, List.mem_cons, not_or] at hv ⊢
        exact ⟨hv.1, hvy, hv.2⟩
    rw [ih (hupd false), ih (hupd true)]

private theorem totalAmpMultAux_amp_congr {F : Type*} [Field F] (ys : List ℕ)
    {a₁ a₂ : FExpr F} (h : ∀ env, a₁.eval env = a₂.eval env) (env : ℕ → Bool) :
    totalAmpMultAux ys a₁ env = totalAmpMultAux ys a₂ env := by
  induction ys generalizing env with
  | nil => exact h env
  | cons y ys ih => simp only [totalAmpMultAux, ih]

private theorem totalAmpMultAux_mul_left {F : Type*} [Field F] (ys : List ℕ) (s amp : FExpr F)
    (hs : Disjoint s.fv ys.toFinset) (env : ℕ → Bool) :
    totalAmpMultAux ys (.mul s amp) env = s.eval env * totalAmpMultAux ys amp env := by
  induction ys generalizing env with
  | nil => simp [totalAmpMultAux]
  | cons y ys ih =>
    have hy : y ∉ s.fv := fun hmem => Finset.disjoint_left.mp hs hmem (by simp)
    have hys : Disjoint s.fv ys.toFinset :=
      hs.mono_right fun v hv => by
        simp only [List.toFinset_cons, Finset.mem_insert, List.mem_toFinset] at hv ⊢
        exact Or.inr hv
    simp only [totalAmpMultAux, ih hys, FExpr.eval_update_of_notMem hy, ← mul_add]

private theorem totalAmpMultAux_subst {F : Type*} [Field F] (ys : List ℕ) (amp : FExpr F)
    (x : ℕ) (g : BoolExpr) (hx : x ∉ ys) (hg : Disjoint g.fv ys.toFinset) (env : ℕ → Bool) :
    totalAmpMultAux ys (amp.subst x g) env =
      totalAmpMultAux ys amp (Function.update env x (g.eval env)) := by
  induction ys generalizing env with
  | nil => exact FExpr.eval_subst env x g amp
  | cons y ys ih =>
    simp only [List.mem_cons, not_or] at hx
    have hy : y ∉ g.fv := fun hmem => Finset.disjoint_left.mp hg hmem (by simp)
    have hys : Disjoint g.fv ys.toFinset :=
      hg.mono_right fun v hv => by
        simp only [List.toFinset_cons, Finset.mem_insert, List.mem_toFinset] at hv ⊢
        exact Or.inr hv
    simp only [totalAmpMultAux, ih hx.2 hys, BoolExpr.eval_update_of_notMem hy]
    rw [Function.update_comm (Ne.symm hx.1), Function.update_comm (Ne.symm hx.1)]

private theorem totalAmpMultAux_swap {F : Type*} [Field F] (x y : ℕ) (ys : List ℕ)
    (amp : FExpr F) (env : ℕ → Bool) :
    totalAmpMultAux (x :: y :: ys) amp env = totalAmpMultAux (y :: x :: ys) amp env := by
  by_cases hxy : x = y
  · subst hxy; rfl
  · simp only [totalAmpMultAux]
    rw [Function.update_comm hxy false false env, Function.update_comm hxy false true env,
      Function.update_comm hxy true false env, Function.update_comm hxy true true env]
    ring

private noncomputable def charTwoInvariant {F : Type*} [Field F] {n : ℕ}
    (Ψ : MultSOP F n) (env : ℕ → Bool) : F :=
  @ite _ (∀ (e : ℕ → Bool) (i : Fin n), (Ψ.ket i).eval e = false) (Classical.propDecidable _)
    (totalAmpMultAux Ψ.boundVars Ψ.amp env) 0

private theorem charTwoInvariant_eq_of_FEquiv {F : Type*} [Field F] (h2 : (2 : F) = 0)
    {n : ℕ} {Ψ Φ : MultSOP F n} (h : FEquiv Ψ Φ) :
    charTwoInvariant Ψ = charTwoInvariant Φ := by
  classical
  induction h with
  | refl => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  | amp_congr ys ha ket =>
    funext env
    simp only [charTwoInvariant]
    split_ifs
    · exact totalAmpMultAux_amp_congr ys (fun e => ha.sound e) env
    · rfl
  | @ket_congr ys a ket₁ ket₂ hket =>
    have hcond : (∀ e i, (ket₁ i).eval e = false) ↔ (∀ e i, (ket₂ i).eval e = false) :=
      ⟨fun h e i => (hket i).sound e ▸ h e i,
       fun h e i => ((hket i).sound e).symm ▸ h e i⟩
    funext env
    simp only [charTwoInvariant, hcond]
  | sumVar_congr y _ ih =>
    funext env
    have hsum (X : MultSOP F n) :
        charTwoInvariant (X.sumVar y) env =
          charTwoInvariant X (Function.update env y false) +
          charTwoInvariant X (Function.update env y true) := by
      simp only [charTwoInvariant, MultSOP.boundVars_sumVar, MultSOP.amp_sumVar,
        MultSOP.ket_sumVar, totalAmpMultAux]
      split_ifs <;> simp
    rw [hsum, hsum, ih]
  | mulAmp_congr s hΨ hΦ _ ih =>
    funext env
    have hmul (X : MultSOP F n) (hX : Disjoint s.fv X.boundVars.toFinset) :
        charTwoInvariant (X.mulAmp s) env = s.eval env * charTwoInvariant X env := by
      simp only [charTwoInvariant, MultSOP.boundVars_mulAmp, MultSOP.amp_mulAmp,
        MultSOP.ket_mulAmp]
      split_ifs
      · exact totalAmpMultAux_mul_left _ _ _ hX env
      · simp
    rw [hmul _ hΨ, hmul _ hΦ, ih]
  | swap_bound x y ys a ket =>
    funext env
    simp only [charTwoInvariant]
    split_ifs
    · exact totalAmpMultAux_swap x y ys a env
    · rfl
  | alpha_rename x y ys a ket hx hy =>
    have hyk : ∀ i, y ∉ (ket i).fv := fun i hmem =>
      hy (MultSOP.mem_allVars_iff.mpr (Or.inr (Or.inl ⟨i, hmem⟩)))
    have hya : y ∉ a.fv := fun hmem =>
      hy (MultSOP.mem_allVars_iff.mpr (Or.inl hmem))
    have hyb : y ∉ ys := fun hmem =>
      hy (MultSOP.mem_allVars_iff.mpr (Or.inr (Or.inr hmem)))
    have hcond : (∀ e i, (ket i).eval e = false) ↔
        (∀ e i, ((ket i).subst x (.var y)).eval e = false) := by
      constructor
      · intro h e i; rw [BoolExpr.eval_subst]; exact h _ i
      · intro h e i
        have h' := h (Function.update e y (e x)) i
        rw [BoolExpr.eval_subst, BoolExpr.eval_var, Function.update_self] at h'
        have heq := BoolExpr.eval_congr (f := ket i)
          (env₁ := Function.update (Function.update e y (e x)) x (e x)) (env₂ := e)
          fun v hv => by
            by_cases hvx : v = x
            · subst hvx; simp
            · have hvy : v ≠ y := fun heq => hyk i (heq ▸ hv)
              simp [Function.update_of_ne hvx, Function.update_of_ne hvy]
        exact heq.symm.trans h'
    funext env
    simp only [charTwoInvariant, hcond]
    split_ifs
    · simp only [totalAmpMultAux]
      have hdisj : Disjoint (BoolExpr.var y).fv ys.toFinset := by simp [hyb]
      have hstep (c : Bool) :
          totalAmpMultAux ys (a.subst x (.var y)) (Function.update env y c) =
          totalAmpMultAux ys a (Function.update env x c) := by
        rw [totalAmpMultAux_subst ys a x (.var y) hx hdisj]
        simp only [BoolExpr.eval_var, Function.update_self]
        apply totalAmpMultAux_congr
        intro v hv
        simp only [Finset.mem_sdiff, List.mem_toFinset] at hv
        by_cases hvx : v = x
        · subst hvx; simp
        · have hvy : v ≠ y := fun heq => hya (heq ▸ hv.1)
          simp [Function.update_of_ne hvx, Function.update_of_ne hvy]
      rw [hstep false, hstep true]
    · rfl
  | ruleH x y f Ψ hxy hfx hfy hyΨ hxΨ hfΨ =>
    funext env
    have hdisj : Disjoint (FExpr.pow (.const (-1 : F))
        (.mul (.var y) (.xor (.var x) f))).fv Ψ.boundVars.toFinset := by
      rw [Finset.disjoint_left]
      intro v hv hvb
      simp only [FExpr.fv_pow, FExpr.fv_const, Finset.empty_union, BoolExpr.fv_mul,
        BoolExpr.fv_var, BoolExpr.fv_xor, Finset.mem_union, Finset.mem_singleton] at hv
      rw [List.mem_toFinset] at hvb
      rcases hv with rfl | rfl | hvf
      · exact hyΨ (MultSOP.mem_allVars_iff.mpr (Or.inr (Or.inr hvb)))
      · exact hxΨ hvb
      · exact Finset.disjoint_left.mp hfΨ hvf (by simpa using hvb)
    have hya : y ∉ Ψ.amp.fv := fun hmem =>
      hyΨ (MultSOP.mem_allVars_iff.mpr (Or.inl hmem))
    have hlhs_zero : totalAmpMultAux (x :: y :: Ψ.boundVars)
        (.mul (.pow (.const (-1)) (.mul (.var y) (.xor (.var x) f))) Ψ.amp) env = 0 := by
      simp only [totalAmpMultAux]
      rw [totalAmpMultAux_mul_left _ _ _ hdisj, totalAmpMultAux_mul_left _ _ _ hdisj,
        totalAmpMultAux_mul_left _ _ _ hdisj, totalAmpMultAux_mul_left _ _ _ hdisj]
      have hdrop (cx cy : Bool) :
          totalAmpMultAux Ψ.boundVars Ψ.amp (Function.update (Function.update env x cx) y cy) =
          totalAmpMultAux Ψ.boundVars Ψ.amp (Function.update env x cx) := by
        apply totalAmpMultAux_congr
        intro v hv
        simp only [Finset.mem_sdiff] at hv
        have hvy : v ≠ y := fun heq => hya (heq ▸ hv.1)
        simp [Function.update_of_ne hvy]
      rw [hdrop false false, hdrop false true, hdrop true false, hdrop true true]
      simp only [FExpr.eval_pow, FExpr.eval_const, BoolExpr.eval_mul, BoolExpr.eval_var,
        BoolExpr.eval_xor, Function.update_self, Function.update_of_ne hxy,
        BoolExpr.eval_update_of_notMem hfy, BoolExpr.eval_update_of_notMem hfx]
      cases hf : f.eval env
      · have hval :
            1 * totalAmpMultAux Ψ.boundVars Ψ.amp (Function.update env x false) +
              1 * totalAmpMultAux Ψ.boundVars Ψ.amp (Function.update env x false) +
            (1 * totalAmpMultAux Ψ.boundVars Ψ.amp (Function.update env x true) +
              (-1) * totalAmpMultAux Ψ.boundVars Ψ.amp (Function.update env x true)) =
            2 * totalAmpMultAux Ψ.boundVars Ψ.amp (Function.update env x false) := by ring
        simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, Bool.true_and, Bool.xor_false]
        rw [hval, h2, zero_mul]
      · have hval :
            1 * totalAmpMultAux Ψ.boundVars Ψ.amp (Function.update env x false) +
              (-1) * totalAmpMultAux Ψ.boundVars Ψ.amp (Function.update env x false) +
            (1 * totalAmpMultAux Ψ.boundVars Ψ.amp (Function.update env x true) +
              1 * totalAmpMultAux Ψ.boundVars Ψ.amp (Function.update env x true)) =
            2 * totalAmpMultAux Ψ.boundVars Ψ.amp (Function.update env x true) := by ring
        simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, Bool.true_and,
          Bool.false_xor, Bool.xor_self]
        rw [hval, h2, zero_mul]
    have hrhs_zero : totalAmpMultAux Ψ.boundVars
        (.mul (.const 2) (Ψ.amp.subst x f)) env = 0 := by
      rw [totalAmpMultAux_mul_left _ _ _ (by simp), FExpr.eval_const, h2, zero_mul]
    simp only [charTwoInvariant]
    split_ifs
    · rw [hlhs_zero, hrhs_zero]
    · exact hlhs_zero
    · exact hrhs_zero.symm
    · rfl
  | ruleO x y z a₁ a₂ Ψ hyz hyx hzx hxΨ hyΨ hzΨ hza₁ hya₂ ha₁Ψ ha₂Ψ =>
    funext env
    simp only [charTwoInvariant]
    split_ifs
    · have hdisj₁ : Disjoint (FExpr.mul (.pow a₁ (.var x)) (.pow a₂ (BoolExpr.var x).neg)).fv
          Ψ.boundVars.toFinset := by
        rw [Finset.disjoint_left]
        intro v hv hvb
        simp only [FExpr.fv_mul, FExpr.fv_pow, BoolExpr.fv_var, BoolExpr.fv_neg,
          Finset.mem_union, Finset.mem_singleton] at hv
        rw [List.mem_toFinset] at hvb
        rcases hv with (hv1 | rfl) | (hv2 | rfl)
        · exact Finset.disjoint_left.mp ha₁Ψ hv1 (by simpa using hvb)
        · exact hxΨ hvb
        · exact Finset.disjoint_left.mp ha₂Ψ hv2 (by simpa using hvb)
        · exact hxΨ hvb
      have hyamp : y ∉ Ψ.amp.fv := fun hm => hyΨ (MultSOP.mem_allVars_iff.mpr (Or.inl hm))
      have hzamp : z ∉ Ψ.amp.fv := fun hm => hzΨ (MultSOP.mem_allVars_iff.mpr (Or.inl hm))
      have hdrop (cy cz : Bool) :
          totalAmpMultAux Ψ.boundVars Ψ.amp (Function.update (Function.update env y cy) z cz) =
          totalAmpMultAux Ψ.boundVars Ψ.amp env := by
        apply totalAmpMultAux_congr
        intro v hv
        simp only [Finset.mem_sdiff] at hv
        have hvy : v ≠ y := fun heq => hyamp (heq ▸ hv.1)
        have hvz : v ≠ z := fun heq => hzamp (heq ▸ hv.1)
        simp [Function.update_of_ne hvy, Function.update_of_ne hvz]
      have hlhs : totalAmpMultAux (y :: z :: Ψ.boundVars)
          (.mul (.mul (.pow a₁ (.var x)) (.pow a₂ (BoolExpr.var x).neg)) Ψ.amp) env = 0 := by
        simp only [totalAmpMultAux]
        rw [totalAmpMultAux_mul_left _ _ _ hdisj₁, totalAmpMultAux_mul_left _ _ _ hdisj₁,
          totalAmpMultAux_mul_left _ _ _ hdisj₁, totalAmpMultAux_mul_left _ _ _ hdisj₁,
          hdrop false false, hdrop false true, hdrop true false, hdrop true true]
        simp only [FExpr.eval_mul, FExpr.eval_pow, BoolExpr.eval_var, BoolExpr.eval_neg,
          Function.update_of_ne (Ne.symm hzx), Function.update_of_ne (Ne.symm hyx),
          FExpr.eval_update_of_notMem hza₁]
        have ha₂_eq (cy cz : Bool) :
            a₂.eval (Function.update (Function.update env y cy) z cz) =
            a₂.eval (Function.update env z cz) := by
          rw [Function.update_comm hyz]
          exact FExpr.eval_update_of_notMem hya₂ cy
        rw [ha₂_eq false false, ha₂_eq false true, ha₂_eq true false, ha₂_eq true true]
        cases env x
        · simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false, one_mul]
          have hval :
              a₂.eval (Function.update env z false) * totalAmpMultAux Ψ.boundVars Ψ.amp env +
                a₂.eval (Function.update env z true) * totalAmpMultAux Ψ.boundVars Ψ.amp env +
              (a₂.eval (Function.update env z false) * totalAmpMultAux Ψ.boundVars Ψ.amp env +
                a₂.eval (Function.update env z true) * totalAmpMultAux Ψ.boundVars Ψ.amp env) =
              2 * ((a₂.eval (Function.update env z false) +
                a₂.eval (Function.update env z true)) *
                totalAmpMultAux Ψ.boundVars Ψ.amp env) := by ring
          rw [hval, h2, zero_mul]
        · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true, mul_one]
          have hval :
              a₁.eval (Function.update env y false) * totalAmpMultAux Ψ.boundVars Ψ.amp env +
                a₁.eval (Function.update env y false) * totalAmpMultAux Ψ.boundVars Ψ.amp env +
              (a₁.eval (Function.update env y true) * totalAmpMultAux Ψ.boundVars Ψ.amp env +
                a₁.eval (Function.update env y true) * totalAmpMultAux Ψ.boundVars Ψ.amp env) =
              2 * ((a₁.eval (Function.update env y false) +
                a₁.eval (Function.update env y true)) *
                totalAmpMultAux Ψ.boundVars Ψ.amp env) := by ring
          rw [hval, h2, zero_mul]
      have hrhs : totalAmpMultAux (y :: Ψ.boundVars)
          (.mul (.const 2)
            (.mul (.mul (.pow a₁ (.var x)) (.pow (a₂.subst z (.var y)) (BoolExpr.var x).neg))
              Ψ.amp)) env = 0 := by
        rw [totalAmpMultAux_mul_left _ _ _ (by simp), FExpr.eval_const, h2, zero_mul]
      rw [hlhs, hrhs]
    · rfl
  | ruleA h2ne _ _ _ _ _ _ _ _ =>
    exact (h2ne h2).elim

/-- Incompleteness of `FEquiv` over every field `F` of characteristic `2` (`n ≥ 1`):
`1 |0 ⋯ 0⟩` and its normal form denote the same vector in `F^{2^n}`, yet are not
`FEquiv`-equivalent. -/
theorem multiplicative_incomplete_of_two_eq_zero {F : Type*} [Field F] (h2 : (2 : F) = 0)
    {n : ℕ} (hn : 1 ≤ n) :
    ∃ Ψ Φ : MultSOP F n,
      Ψ.IsClosed ∧ Φ.IsClosed ∧ Ψ.denote = Φ.denote ∧ ¬ FEquiv Ψ Φ := by
  let v : (Fin n → Bool) → F := fun b => if (fun _ => false) = b then 1 else 0
  let Ψ : MultSOP F n := ⟨[], .const 1, fun _ => .zero⟩
  let Φ : MultSOP F n := MultSOP.normalForm v
  have hΨc : Ψ.IsClosed := by
    rw [MultSOP.isClosed_iff]
    intro x hx
    simp [Ψ] at hx
  have hΦc : Φ.IsClosed := MultSOP.isClosed_normalForm v
  have hden : Ψ.denote = Φ.denote := by
    rw [MultSOP.denote_normalForm]
    funext b
    simp [Ψ, v]
  refine ⟨Ψ, Φ, hΨc, hΦc, hden, fun heq => ?_⟩
  have hinv := congrFun (charTwoInvariant_eq_of_FEquiv h2 heq) (fun _ => false)
  have hΨ_inv : charTwoInvariant Ψ (fun _ => false) = 1 := by
    simp [charTwoInvariant, Ψ, totalAmpMultAux]
  have hΦ_inv : charTwoInvariant Φ (fun _ => false) = 0 := by
    have hnot : ¬ (∀ (e : ℕ → Bool) (i : Fin n), (Φ.ket i).eval e = false) := by
      intro hall
      have := hall (fun _ => true) ⟨0, hn⟩
      simp [Φ] at this
    simp [charTwoInvariant, hnot]
  rw [hΨ_inv, hΦ_inv] at hinv
  exact one_ne_zero hinv

/-- Concrete characteristic-2 counterexample over `ZMod 2`. -/
theorem multiplicative_incomplete_zmod2 :
    let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    ∃ Ψ Φ : MultSOP (ZMod 2) 1,
      Ψ.IsClosed ∧ Φ.IsClosed ∧ Ψ.denote = Φ.denote ∧ ¬ FEquiv Ψ Φ := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  exact multiplicative_incomplete_of_two_eq_zero (F := ZMod 2) (by decide) le_rfl

/-- Exact characterization of Theorem 4.3 for `n ≥ 1`: over a field `F`, `FEquiv`
is complete for closed multiplicative sums if and only if `(2 : F) ≠ 0`. -/
theorem multiplicative_complete_iff_two_ne_zero {F : Type*} [Field F] {n : ℕ} (hn : 1 ≤ n) :
    (∀ Ψ Φ : MultSOP F n,
      Ψ.IsClosed → Φ.IsClosed → Ψ.denote = Φ.denote → FEquiv Ψ Φ) ↔ (2 : F) ≠ 0 := by
  constructor
  · intro hcomp h2
    rcases multiplicative_incomplete_of_two_eq_zero h2 hn with ⟨Ψ, Φ, hΨ, hΦ, hden, hne⟩
    exact hne (hcomp Ψ Φ hΨ hΦ hden)
  · intro h2 Ψ Φ hΨ hΦ hden
    exact multiplicative_complete h2 hΨ hΦ hden

end Papers.arxiv_2306_16369
