module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anna A. Taranenko, "Products of
   multidimensional matrices, stochastic matrices, and permanents", arXiv:2303.17278,
   https://arxiv.org/abs/2303.17278. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_17278.Operations

/-!
# Stochastic Matrix Products

Formalization of Section 3 of A. A. Taranenko, *Products of
multidimensional matrices, stochastic matrices, and permanents* (`arXiv:2303.17278`), built on
`Hypermatrix`, `IsKStochastic`, and `IsPolystochastic` under standard Lean axioms.

## Main declarations

* `IsKStochastic.outerProd` (Theorem 1): stochasticity degree `max (d₁ + k₂) (d₂ + k₁)` and
  rescaling `(n : ℝ) ^ ((k₁ + k₂ : ℤ) - max (d₁ + k₂) (d₂ + k₁))` of the outer product.
* `IsKStochastic.kroneckerProd`, `IsKStochastic.kroneckerProd_same_order`,
  `IsPolystochastic.kroneckerProd`, `kroneckerProd_stochastic_distinct_order_counterexample`
  (Theorem 2): stochasticity degree `max k₁ k₂` of the Kronecker product, polystochasticity
  preservation, and a non-degenerate (`n₁ = 2, n₂ = 3, d = 2`) counterexample showing no single
  scalar base `c` independent of `(k₁, k₂)` works for distinct orders `n₁ ≠ n₂`.
* `IsKStochastic.contract` (Theorem 3): `(n : ℝ)⁻¹ • contract S A` is `k`-stochastic when
  `k + S.card ≤ d`.
* `IsKStochastic.project_of_card_lt`, `IsKStochastic.project_of_le_card` (Theorem 4):
  `project S A` is `(k - S.card)`-stochastic when `S.card < k` and a scalar multiple of the
  uniform matrix when `k ≤ S.card ≤ d`.
* `IsKStochastic.dotProd`, `IsPolystochastic.dotProd`, `child_wanless_dotProd_counterexample`
  (Theorem 5): corrected stochasticity degree `r = max (k₁ + d₂) (k₂ + d₁)` for the dot product,
  polystochasticity of the dot product, and the `2`-dimensional `2`-stochastic counterexample
  refuting the `r - 2` bound in Child–Wanless.
* `IsPolystochastic.dotProd_uniformMatrix`, `IsPolystochastic.uniformMatrix_dotProd`
  (Proposition 14): absorbing laws `A · J_n^t = J_n^{d+t-2}` and `J_n^t · A = J_n^{d+t-2}`.
* `IsPolystochastic.circleProd`, `circleProd_kStochastic_not_kStochastic_counterexample`
  (Theorem 6 & Section 3 remark): the circle product of polystochastic matrices is unconditionally
  polystochastic across all dimensions `d₁, d₂ ≥ 1`, whereas the circle product of `k`-stochastic
  matrices with `k > 1` need not be `r`-stochastic for any `r`.
* `IsPolystochastic.circleProd_uniformMatrix`, `circleProd_uniformMatrix_dim_one`,
  `prop15_right_dim_one_counterexample`, `IsPolystochastic.uniformMatrix_circleProd`
  (Proposition 15): absorbing laws `A ∘ J_n^t = J_n^{(d-1)(t-1)+1}` (`2 ≤ d`) and
  `J_n^t ∘ A = J_n^{(t-1)(d-1)+1}` (`1 ≤ d`), exact `d = 1` identity `A ∘ J_n^t = A`, and
  counterexample to `A ∘ J_n^t = J_n^1` at `d = 1, n = 2`.
-/

@[expose] public section

namespace Papers.arxiv_2303_17278

open Hypermatrix

/-! ### Auxiliary lemmas for `k`-stochastic and polystochastic hypermatrices -/

section Helpers

/-- Reindexing the dimension of a `k`-stochastic hypermatrix along `finCongr` preserves
`k`-stochasticity. -/
theorem IsKStochastic.finCongr {d₁ d₂ n k : ℕ} (h : d₁ = d₂)
    {A : Hypermatrix d₁ (Fin n) ℝ} (hA : A.IsKStochastic k) :
    IsKStochastic k (fun γ : Fin d₂ → Fin n ↦ A (γ ∘ _root_.finCongr h)) := by
  subst h; simpa using hA

/-- Reindexing the dimension of a polystochastic hypermatrix along `finCongr` preserves
polystochasticity. -/
theorem IsPolystochastic.finCongr {d₁ d₂ n : ℕ} (h : d₁ = d₂)
    {A : Hypermatrix d₁ (Fin n) ℝ} (hA : A.IsPolystochastic) :
    IsPolystochastic (fun γ : Fin d₂ → Fin n ↦ A (γ ∘ _root_.finCongr h)) :=
  (isPolystochastic_iff _).mpr (IsKStochastic.finCongr h ((isPolystochastic_iff A).mp hA))

/-- Fixing the last coordinate of a `k`-stochastic `(d + 1)`-dimensional hypermatrix (`k ≤ d`)
yields a `k`-stochastic `d`-dimensional hypermatrix. -/
theorem IsKStochastic.slice_last {d n k : ℕ} {A : Hypermatrix (d + 1) (Fin n) ℝ}
    (hA : A.IsKStochastic k) (hkd : k ≤ d) (i : Fin n) :
    IsKStochastic k (fun α : Fin d → Fin n ↦ A (Fin.snoc α i)) := by
  rcases (isKStochastic_iff k A).mp hA with ⟨-, hnn, hsum⟩
  refine (isKStochastic_iff k _).mpr ⟨hkd, fun α ↦ hnn _, fun F hF x₀ ↦ ?_⟩
  let emb : Fin d ↪ Fin (d + 1) := ⟨Fin.castSucc, Fin.castSucc_injective d⟩
  let F' : Finset (Fin (d + 1)) := insert (Fin.last d) (F.map emb)
  have hlast_notMem : Fin.last d ∉ F.map emb := by
    simp only [Finset.mem_map, emb, Function.Embedding.coeFn_mk]
    rintro ⟨j, -, hj⟩; exact Fin.castSucc_ne_last j hj
  have hF' : F'.card = (d + 1) - k := by
    rw [Finset.card_insert_of_notMem hlast_notMem, Finset.card_map, hF]; omega
  let x' : F' → Fin n := fun p ↦
    if hp : p.1 = Fin.last d then i
    else x₀ ⟨⟨p.1.1, by have := p.1.2; have := Fin.val_ne_of_ne hp; simp at *; omega⟩, by
      rcases Finset.mem_map.mp ((Finset.mem_insert.mp p.2).resolve_left hp) with ⟨j, hj, hjp⟩
      have hv := congrArg Fin.val hjp; dsimp [emb] at hv
      have hjeq : j = ⟨p.1.1, by have := p.1.2; have := Fin.val_ne_of_ne hp; simp at *; omega⟩ :=
        Fin.ext hv
      rwa [← hjeq]⟩
  have hx'_cast : ∀ (q : F) (hq : q.1.castSucc ∈ F'), x' ⟨q.1.castSucc, hq⟩ = x₀ q := by
    intro q hq; dsimp [x']; simp only [Fin.castSucc_ne_last]; rfl
  rw [← hsum F' hF' x']
  refine Finset.sum_bij (fun α _ ↦ Fin.snoc α i)
    (fun α hα ↦ mem_planeFinset_iff.mpr fun p ↦ ?_)
    (fun _ _ _ _ h ↦ funext fun j ↦ by simpa using congrFun h j.castSucc)
    (fun β hβ ↦ ⟨Fin.init β, mem_planeFinset_iff.mpr fun q ↦ ?_, funext fun l ↦ ?_⟩)
    (fun _ _ ↦ rfl)
  · by_cases hp : p.1 = Fin.last d
    · dsimp [x']; simp only [hp, ↓reduceDIte, Fin.snoc_last]
    · rcases Finset.mem_map.mp ((Finset.mem_insert.mp p.2).resolve_left hp) with ⟨j, hj, hjp⟩
      have hp_eq : p = ⟨j.castSucc, Finset.mem_insert_of_mem (Finset.mem_map.mpr ⟨j, hj, rfl⟩)⟩ :=
        Subtype.ext hjp.symm
      rw [hp_eq, Fin.snoc_castSucc, hx'_cast ⟨j, hj⟩]
      exact (mem_planeFinset_iff.mp hα) ⟨j, hj⟩
  · have hqF' : q.1.castSucc ∈ F' :=
      Finset.mem_insert_of_mem (Finset.mem_map.mpr ⟨q.1, q.2, rfl⟩)
    have h1 := (mem_planeFinset_iff.mp hβ) ⟨q.1.castSucc, hqF'⟩
    rw [hx'_cast q] at h1; simpa [Fin.init] using h1
  · refine Fin.lastCases ?_ (fun j ↦ by simp [Fin.init]) l
    have h1 := (mem_planeFinset_iff.mp hβ) ⟨Fin.last d, Finset.mem_insert_self _ _⟩
    dsimp [x'] at h1; simp only [↓reduceDIte] at h1; rw [Fin.snoc_last]; exact h1.symm

/-- Every line along the last coordinate of a polystochastic hypermatrix sums to `1`. -/
theorem IsPolystochastic.sum_snoc {d n : ℕ} {A : Hypermatrix (d + 1) (Fin n) ℝ}
    (hA : A.IsPolystochastic) (α : Fin d → Fin n) :
    ∑ k : Fin n, A (Fin.snoc α k) = 1 := by
  rcases (isKStochastic_iff 1 A).mp ((isPolystochastic_iff A).mp hA) with ⟨-, -, hsum⟩
  let F : Finset (Fin (d + 1)) := Finset.univ.erase (Fin.last d)
  have hF : F.card = (d + 1) - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
  let x₀ : F → Fin n := fun p ↦ α (p.1.castPred (Finset.mem_erase.mp p.2).1)
  rw [← hsum F hF x₀]
  refine Finset.sum_bij (fun k _ ↦ Fin.snoc α k)
    (fun k _ ↦ mem_planeFinset_iff.mpr fun p ↦ ?_)
    (fun _ _ _ _ h ↦ by simpa using congrFun h (Fin.last d))
    (fun β hβ ↦ ⟨β (Fin.last d), Finset.mem_univ _, funext fun l ↦ ?_⟩)
    (fun _ _ ↦ rfl)
  · have hpne : p.1 ≠ Fin.last d := (Finset.mem_erase.mp p.2).1
    rw [(Fin.castSucc_castPred p.1 hpne).symm, Fin.snoc_castSucc]
  · refine Fin.lastCases (by simp) (fun j ↦ ?_) l
    have hjF : j.castSucc ∈ F := Finset.mem_erase.mpr ⟨Fin.castSucc_ne_last j, Finset.mem_univ _⟩
    have h1 := (mem_planeFinset_iff.mp hβ) ⟨j.castSucc, hjF⟩
    dsimp [x₀] at h1; simpa using h1.symm

/-- Every line along the first coordinate of a polystochastic hypermatrix sums to `1`. -/
theorem IsPolystochastic.sum_cons {d n : ℕ} {A : Hypermatrix (d + 1) (Fin n) ℝ}
    (hA : A.IsPolystochastic) (β : Fin d → Fin n) :
    ∑ k : Fin n, A (Fin.cons k β) = 1 := by
  rcases (isKStochastic_iff 1 A).mp ((isPolystochastic_iff A).mp hA) with ⟨-, -, hsum⟩
  let F : Finset (Fin (d + 1)) := Finset.univ.erase 0
  have hF : F.card = (d + 1) - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
  let x₀ : F → Fin n := fun p ↦ β (p.1.pred (Finset.mem_erase.mp p.2).1)
  rw [← hsum F hF x₀]
  refine Finset.sum_bij (fun k _ ↦ Fin.cons k β)
    (fun k _ ↦ mem_planeFinset_iff.mpr fun p ↦ ?_)
    (fun _ _ _ _ h ↦ by simpa using congrFun h 0)
    (fun α hα ↦ ⟨α 0, Finset.mem_univ _, funext fun l ↦ ?_⟩)
    (fun _ _ ↦ rfl)
  · have hpne : p.1 ≠ 0 := (Finset.mem_erase.mp p.2).1
    rw [(Fin.succ_pred p.1 hpne).symm, Fin.cons_succ]
  · refine Fin.cases (by simp) (fun j ↦ ?_) l
    have hjF : j.succ ∈ F := Finset.mem_erase.mpr ⟨Fin.succ_ne_zero j, Finset.mem_univ _⟩
    have h1 := (mem_planeFinset_iff.mp hα) ⟨j.succ, hjF⟩
    dsimp [x₀] at h1; simpa using h1.symm

/-- Fixing the first coordinate of a `k`-stochastic `(d + 1)`-dimensional hypermatrix (`k ≤ d`)
yields a `k`-stochastic `d`-dimensional hypermatrix. -/
theorem IsKStochastic.slice_zero {d n k : ℕ} {A : Hypermatrix (d + 1) (Fin n) ℝ}
    (hA : A.IsKStochastic k) (hkd : k ≤ d) (i : Fin n) :
    IsKStochastic k (fun β : Fin d → Fin n ↦ A (Fin.cons i β)) := by
  rcases (isKStochastic_iff k A).mp hA with ⟨-, hnn, hsum⟩
  refine (isKStochastic_iff k _).mpr ⟨hkd, fun β ↦ hnn _, fun F hF x₀ ↦ ?_⟩
  let emb : Fin d ↪ Fin (d + 1) := ⟨Fin.succ, Fin.succ_injective d⟩
  let F' : Finset (Fin (d + 1)) := insert 0 (F.map emb)
  have h0_notMem : (0 : Fin (d + 1)) ∉ F.map emb := by
    simp only [Finset.mem_map, emb, Function.Embedding.coeFn_mk]
    rintro ⟨j, -, hj⟩; exact Fin.succ_ne_zero j hj
  have hF' : F'.card = (d + 1) - k := by
    rw [Finset.card_insert_of_notMem h0_notMem, Finset.card_map, hF]; omega
  let x' : F' → Fin n := fun p ↦
    if hp : p.1 = 0 then i
    else x₀ ⟨p.1.pred hp, by
      rcases Finset.mem_map.mp ((Finset.mem_insert.mp p.2).resolve_left hp) with ⟨j, hj, hjp⟩
      have hjeq : j = p.1.pred hp := Fin.succ_inj.mp (hjp.trans (Fin.succ_pred p.1 hp).symm)
      rwa [← hjeq]⟩
  have hx'_succ : ∀ (q : F) (hq : q.1.succ ∈ F'), x' ⟨q.1.succ, hq⟩ = x₀ q := by
    intro q hq; dsimp [x']
    exact congrArg x₀ (Subtype.ext (Fin.pred_succ q.1 (h := Fin.succ_ne_zero q.1)))
  rw [← hsum F' hF' x']
  refine Finset.sum_bij (fun β _ ↦ Fin.cons i β)
    (fun β hβ ↦ mem_planeFinset_iff.mpr fun p ↦ ?_)
    (fun _ _ _ _ h ↦ funext fun j ↦ by simpa using congrFun h j.succ)
    (fun α hα ↦ ⟨Fin.tail α, mem_planeFinset_iff.mpr fun q ↦ ?_, funext fun l ↦ ?_⟩)
    (fun _ _ ↦ rfl)
  · by_cases hp : p.1 = 0
    · dsimp [x']; simp only [hp, ↓reduceDIte, Fin.cons_zero]
    · rcases Finset.mem_map.mp ((Finset.mem_insert.mp p.2).resolve_left hp) with ⟨j, hj, hjp⟩
      have hp_eq :
          p = ⟨j.succ, Finset.mem_insert_of_mem (Finset.mem_map.mpr ⟨j, hj, rfl⟩)⟩ :=
        Subtype.ext hjp.symm
      rw [hp_eq, Fin.cons_succ, hx'_succ ⟨j, hj⟩]
      exact (mem_planeFinset_iff.mp hβ) ⟨j, hj⟩
  · have hqF' : q.1.succ ∈ F' :=
      Finset.mem_insert_of_mem (Finset.mem_map.mpr ⟨q.1, q.2, rfl⟩)
    have h1 := (mem_planeFinset_iff.mp hα) ⟨q.1.succ, hqF'⟩
    rw [hx'_succ q] at h1; simpa [Fin.tail] using h1
  · refine Fin.cases ?_ (fun j ↦ by simp [Fin.tail]) l
    have h1 := (mem_planeFinset_iff.mp hα) ⟨0, Finset.mem_insert_self _ _⟩
    dsimp [x'] at h1; rw [Fin.cons_zero]; exact h1.symm

private theorem sum_planeFinset_comp_of_compl_eq_singleton {N m n : ℕ}
    {F : Finset (Fin N)} {c₀ : Fin N} (hc₀ : complFinset F = {c₀})
    (x₀ : F → Fin n) (emb : Fin m → Fin N) (hemb : Function.Injective emb)
    (a₀ : Fin m) (ha₀ : emb a₀ = c₀) (f : (Fin m → Fin n) → ℝ) :
    ∑ γ ∈ planeFinset F x₀, f (γ ∘ emb) =
      ∑ δ ∈ planeFinset (Finset.univ.erase a₀)
        (fun p : Finset.univ.erase a₀ ↦ x₀ ⟨emb p.1, by
          have hne : emb p.1 ≠ c₀ := fun h ↦
            (Finset.mem_erase.mp p.2).1 (hemb (h.trans ha₀.symm))
          by_contra hnot
          have hmem : emb p.1 ∈ complFinset F := mem_complFinset_iff.mpr hnot
          rw [hc₀, Finset.mem_singleton] at hmem; exact hne hmem⟩), f δ := by
  have hc₀_notMem : c₀ ∉ F := mem_complFinset_iff.mp (by simp [hc₀])
  have hmem_of_ne : ∀ c : Fin N, c ≠ c₀ → c ∈ F := fun c hne ↦ by
    by_contra hnot
    have hmem : c ∈ complFinset F := mem_complFinset_iff.mpr hnot
    rw [hc₀, Finset.mem_singleton] at hmem; exact hne hmem
  refine Finset.sum_bij (fun γ _ ↦ γ ∘ emb)
    (fun γ hγ ↦ mem_planeFinset_iff.mpr fun p ↦ (mem_planeFinset_iff.mp hγ) ⟨emb p.1, _⟩)
    (fun _ _ _ _ h ↦ funext fun c ↦ by
      by_cases hc : c = c₀
      · subst hc; rw [← ha₀]; exact congrFun h a₀
      · exact ((mem_planeFinset_iff.mp ‹_›) ⟨c, hmem_of_ne c hc⟩).trans
          ((mem_planeFinset_iff.mp ‹_›) ⟨c, hmem_of_ne c hc⟩).symm)
    (fun δ hδ ↦ ⟨fun c ↦ if hc : c ∈ F then x₀ ⟨c, hc⟩ else δ a₀,
      mem_planeFinset_iff.mpr fun q ↦ by simp [q.2], funext fun a ↦ ?_⟩)
    (fun _ _ ↦ rfl)
  dsimp only [Function.comp_apply]
  by_cases ha : a = a₀
  · subst ha; rw [ha₀]; simp only [hc₀_notMem, ↓reduceDIte]
  · have haF : emb a ∈ F := hmem_of_ne _ fun h ↦ ha (hemb (h.trans ha₀.symm))
    simp only [haF, ↓reduceDIte]
    exact ((mem_planeFinset_iff.mp hδ) ⟨a, Finset.mem_erase.mpr ⟨ha, Finset.mem_univ _⟩⟩).symm

end Helpers

/-! ### Theorem 1: Outer product of `k`-stochastic hypermatrices -/

section OuterStochastic

/-- **Theorem 1**: If `A` is `d₁`-dimensional `k₁`-stochastic of order `n` and `B` is
`d₂`-dimensional `k₂`-stochastic of order `n` (`1 ≤ n`), then
`n ^ (k₁ + k₂ - r) • (A × B)` is `(d₁ + d₂)`-dimensional `r`-stochastic for
`r = max (d₁ + k₂) (d₂ + k₁)`. -/
theorem IsKStochastic.outerProd {d₁ d₂ n k₁ k₂ : ℕ}
    {A : Hypermatrix d₁ (Fin n) ℝ} {B : Hypermatrix d₂ (Fin n) ℝ}
    (hA : A.IsKStochastic k₁) (hB : B.IsKStochastic k₂) (hn : 1 ≤ n) :
    IsKStochastic (max (d₁ + k₂) (d₂ + k₁))
      (((n : ℝ) ^ ((k₁ + k₂ : ℤ) - max (d₁ + k₂) (d₂ + k₁))) •
        Papers.arxiv_2303_17278.outerProd A B) := by
  rcases (isKStochastic_iff k₁ A).mp hA with ⟨hk₁d₁, hAnn, _⟩
  rcases (isKStochastic_iff k₂ B).mp hB with ⟨hk₂d₂, hBnn, _⟩
  set r : ℕ := max (d₁ + k₂) (d₂ + k₁)
  have hrd : r ≤ d₁ + d₂ := max_le (by omega) (by omega)
  have hnonneg :
      IsNonneg (((n : ℝ) ^ ((k₁ + k₂ : ℤ) - r)) • Papers.arxiv_2303_17278.outerProd A B) :=
    IsNonneg.smul (zpow_nonneg (Nat.cast_nonneg n) _) fun γ ↦ mul_nonneg (hAnn _) (hBnn _)
  refine (isKStochastic_iff r _).mpr ⟨hrd, hnonneg, fun F hF x₀ ↦ ?_⟩
  let F₁ : Finset (Fin d₁) := Finset.univ.filter fun i : Fin d₁ ↦ Fin.castAdd d₂ i ∈ F
  let F₂ : Finset (Fin d₂) := Finset.univ.filter fun j : Fin d₂ ↦ Fin.natAdd d₁ j ∈ F
  let emb₁ : Fin d₁ ↪ Fin (d₁ + d₂) := ⟨Fin.castAdd d₂, Fin.castAdd_injective d₁ d₂⟩
  let emb₂ : Fin d₂ ↪ Fin (d₁ + d₂) := ⟨Fin.natAdd d₁, Fin.natAdd_injective d₂ d₁⟩
  have hF_eq : F = F₁.map emb₁ ∪ F₂.map emb₂ := by
    ext k
    simp only [Finset.mem_union, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
      emb₁, emb₂, Function.Embedding.coeFn_mk, F₁, F₂]
    refine Fin.addCases (fun i ↦ ⟨fun hi ↦ Or.inl ⟨i, hi, rfl⟩, ?_⟩)
      (fun j ↦ ⟨fun hj ↦ Or.inr ⟨j, hj, rfl⟩, ?_⟩) k
    · rintro (⟨i', hi', h⟩ | ⟨j', _, h⟩)
      · exact (Fin.castAdd_injective d₁ d₂ h) ▸ hi'
      · have hv := congrArg Fin.val h; simp at hv; omega
    · rintro (⟨i', _, h⟩ | ⟨j', hj', h⟩)
      · have hv := congrArg Fin.val h; simp at hv; omega
      · exact (Fin.natAdd_injective d₂ d₁ h) ▸ hj'
  have hdisj : Disjoint (F₁.map emb₁) (F₂.map emb₂) := by
    rw [Finset.disjoint_left]
    simp only [Finset.mem_map, emb₁, emb₂, Function.Embedding.coeFn_mk]
    rintro _ ⟨i, -, rfl⟩ ⟨j, -, h⟩
    have hv := congrArg Fin.val h; simp at hv; omega
  have hcardF : F.card = F₁.card + F₂.card := by
    rw [hF_eq, Finset.card_union_of_disjoint hdisj, Finset.card_map, Finset.card_map]
  have hF₁d₁ : F₁.card ≤ d₁ := by simpa using Finset.card_le_univ F₁
  have hF₂d₂ : F₂.card ≤ d₂ := by simpa using Finset.card_le_univ F₂
  set r₁ : ℕ := d₁ - F₁.card
  set r₂ : ℕ := d₂ - F₂.card
  have hd₁k₂_le : d₁ + k₂ ≤ r := le_max_left _ _
  have hd₂k₁_le : d₂ + k₁ ≤ r := le_max_right _ _
  have hk₁r₁ : k₁ ≤ r₁ := by omega
  have hk₂r₂ : k₂ ≤ r₂ := by omega
  let x₁ : F₁ → Fin n := fun p ↦ x₀ ⟨Fin.castAdd d₂ p.1, (Finset.mem_filter.mp p.2).2⟩
  let x₂ : F₂ → Fin n := fun q ↦ x₀ ⟨Fin.natAdd d₁ q.1, (Finset.mem_filter.mp q.2).2⟩
  have hsum_eq :
      ∑ γ ∈ planeFinset F x₀, Papers.arxiv_2303_17278.outerProd A B γ =
        (∑ α ∈ planeFinset F₁ x₁, A α) * (∑ β ∈ planeFinset F₂ x₂, B β) := by
    rw [Finset.sum_mul_sum, ← Finset.sum_product']
    refine Finset.sum_bij
      (fun (γ : Fin (d₁ + d₂) → Fin n) _ ↦ equivAppend.symm γ)
      (fun γ hγ ↦ Finset.mem_product.mpr ⟨
        mem_planeFinset_iff.mpr fun p ↦
          (mem_planeFinset_iff.mp hγ) ⟨Fin.castAdd d₂ p.1, (Finset.mem_filter.mp p.2).2⟩,
        mem_planeFinset_iff.mpr fun q ↦
          (mem_planeFinset_iff.mp hγ) ⟨Fin.natAdd d₁ q.1, (Finset.mem_filter.mp q.2).2⟩⟩)
      (fun _ _ _ _ h ↦ equivAppend.symm.injective h)
      (fun (p : (Fin d₁ → Fin n) × (Fin d₂ → Fin n)) hp ↦
        ⟨concatIdx p.1 p.2, mem_planeFinset_iff.mpr fun q ↦ ?_, equivAppend.symm_apply_apply p⟩)
      (fun _ _ ↦ by simp)
    rcases Finset.mem_product.mp hp with ⟨hp₁, hp₂⟩
    rcases q with ⟨k, hk⟩; revert hk
    refine Fin.addCases (fun i hi ↦ ?_) (fun j hj ↦ ?_) k
    · rw [concatIdx_apply_castAdd]
      exact (mem_planeFinset_iff.mp hp₁) ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
    · rw [concatIdx_apply_natAdd]
      exact (mem_planeFinset_iff.mp hp₂) ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩⟩
  simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, hsum_eq]
  rw [hA.sum_planeFinset hk₁r₁ (Nat.sub_le d₁ F₁.card) (by omega) x₁,
    hB.sum_planeFinset hk₂r₂ (Nat.sub_le d₂ F₂.card) (by omega) x₂,
    ← pow_add, ← zpow_natCast]
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [← zpow_add₀ hn0]
  have hexp : ((k₁ + k₂ : ℤ) - r) + (((r₁ - k₁) + (r₂ - k₂) : ℕ) : ℤ) = 0 := by
    push_cast; omega
  rw [hexp, zpow_zero]

end OuterStochastic

/-! ### Theorem 2: Kronecker product of `k`-stochastic hypermatrices -/

section KroneckerStochastic

/-- **Theorem 2 (general orders)**: If `A` is `d`-dimensional `k₁`-stochastic of order `n₁`
(`1 ≤ n₁`) and `B` is `d`-dimensional `k₂`-stochastic of order `n₂` (`1 ≤ n₂`), then
`(n₁ ^ (k₁ - r) * n₂ ^ (k₂ - r)) • (A ⊗ B)` is `d`-dimensional `r`-stochastic for
`r = max k₁ k₂`. -/
theorem IsKStochastic.kroneckerProd {d n₁ n₂ k₁ k₂ : ℕ}
    {A : Hypermatrix d (Fin n₁) ℝ} {B : Hypermatrix d (Fin n₂) ℝ}
    (hA : A.IsKStochastic k₁) (hB : B.IsKStochastic k₂) (hn₁ : 1 ≤ n₁) (hn₂ : 1 ≤ n₂) :
    IsKStochastic (max k₁ k₂)
      (((n₁ : ℝ) ^ ((k₁ : ℤ) - max k₁ k₂) * (n₂ : ℝ) ^ ((k₂ : ℤ) - max k₁ k₂)) •
        Papers.arxiv_2303_17278.kroneckerProd A B) := by
  rcases (isKStochastic_iff k₁ A).mp hA with ⟨hk₁d, hAnn, _⟩
  rcases (isKStochastic_iff k₂ B).mp hB with ⟨hk₂d, hBnn, _⟩
  set r : ℕ := max k₁ k₂
  have hrd : r ≤ d := max_le hk₁d hk₂d
  have hnonneg :
      IsNonneg (((n₁ : ℝ) ^ ((k₁ : ℤ) - r) * (n₂ : ℝ) ^ ((k₂ : ℤ) - r)) •
        Papers.arxiv_2303_17278.kroneckerProd A B) :=
    IsNonneg.smul
      (mul_nonneg (zpow_nonneg (Nat.cast_nonneg n₁) _) (zpow_nonneg (Nat.cast_nonneg n₂) _))
      fun γ ↦ mul_nonneg (hAnn _) (hBnn _)
  refine (isKStochastic_iff r _).mpr ⟨hrd, hnonneg, fun F hF x₀ ↦ ?_⟩
  let x₁ : F → Fin n₁ := fun p ↦ (finProdFinEquiv.symm (x₀ p)).1
  let x₂ : F → Fin n₂ := fun p ↦ (finProdFinEquiv.symm (x₀ p)).2
  have hsum_eq :
      ∑ γ ∈ planeFinset F x₀, Papers.arxiv_2303_17278.kroneckerProd A B γ =
        (∑ α ∈ planeFinset F x₁, A α) * (∑ β ∈ planeFinset F x₂, B β) := by
    rw [Finset.sum_mul_sum, ← Finset.sum_product']
    refine Finset.sum_bij
      (fun (γ : Fin d → Fin (n₁ * n₂)) _ ↦
        (fun k ↦ (finProdFinEquiv.symm (γ k)).1, fun k ↦ (finProdFinEquiv.symm (γ k)).2))
      (fun γ hγ ↦ Finset.mem_product.mpr ⟨
        mem_planeFinset_iff.mpr fun q ↦
          congrArg Prod.fst (congrArg finProdFinEquiv.symm ((mem_planeFinset_iff.mp hγ) q)),
        mem_planeFinset_iff.mpr fun q ↦
          congrArg Prod.snd (congrArg finProdFinEquiv.symm ((mem_planeFinset_iff.mp hγ) q))⟩)
      (fun _ _ _ _ h ↦ funext fun k ↦
        finProdFinEquiv.symm.injective
          (Prod.ext (congrFun (congrArg Prod.fst h) k) (congrFun (congrArg Prod.snd h) k)))
      (fun (p : (Fin d → Fin n₁) × (Fin d → Fin n₂)) hp ↦
        ⟨fun k ↦ finProdFinEquiv (p.1 k, p.2 k), mem_planeFinset_iff.mpr fun q ↦ by
          have h1 := (mem_planeFinset_iff.mp (Finset.mem_product.mp hp).1) q
          have h2 := (mem_planeFinset_iff.mp (Finset.mem_product.mp hp).2) q
          dsimp [x₁, x₂] at h1 h2 ⊢; rw [h1, h2, finProdFinEquiv.apply_symm_apply],
        Prod.ext (funext fun k ↦ by simp) (funext fun k ↦ by simp)⟩)
      (fun _ _ ↦ by simp [kroneckerProd_apply])
  simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, hsum_eq]
  rw [hA.sum_planeFinset (le_max_left k₁ k₂) hrd hF x₁,
    hB.sum_planeFinset (le_max_right k₁ k₂) hrd hF x₂, ← zpow_natCast, ← zpow_natCast]
  have hn₁0 : (n₁ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hn₂0 : (n₂ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [mul_mul_mul_comm, ← zpow_add₀ hn₁0, ← zpow_add₀ hn₂0]
  have he₁ : ((k₁ : ℤ) - r) + ((r - k₁ : ℕ) : ℤ) = 0 := by
    have : k₁ ≤ r := le_max_left k₁ k₂; omega
  have he₂ : ((k₂ : ℤ) - r) + ((r - k₂ : ℕ) : ℤ) = 0 := by
    have : k₂ ≤ r := le_max_right k₁ k₂; omega
  rw [he₁, he₂, zpow_zero, zpow_zero, one_mul]

/-- **Theorem 2 (equal orders)**: If `A` and `B` are `d`-dimensional `k₁`- and `k₂`-stochastic
hypermatrices of the same order `n` (`1 ≤ n`), then `n ^ (k₁ + k₂ - 2r) • (A ⊗ B)` is
`d`-dimensional `r`-stochastic for `r = max k₁ k₂`. -/
theorem IsKStochastic.kroneckerProd_same_order {d n k₁ k₂ : ℕ}
    {A : Hypermatrix d (Fin n) ℝ} {B : Hypermatrix d (Fin n) ℝ}
    (hA : A.IsKStochastic k₁) (hB : B.IsKStochastic k₂) (hn : 1 ≤ n) :
    IsKStochastic (max k₁ k₂)
      (((n : ℝ) ^ ((k₁ + k₂ : ℤ) - 2 * max k₁ k₂)) •
        Papers.arxiv_2303_17278.kroneckerProd A B) := by
  have h := IsKStochastic.kroneckerProd hA hB hn hn
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [← zpow_add₀ hn0] at h
  have hexp : ((k₁ : ℤ) - max k₁ k₂) + ((k₂ : ℤ) - max k₁ k₂) =
      (k₁ + k₂ : ℤ) - 2 * max k₁ k₂ := by ring
  rwa [hexp] at h

/-- **Theorem 2 (polystochastic corollary)**: The Kronecker product `A ⊗ B` of two
`d`-dimensional polystochastic hypermatrices of orders `n₁, n₂ ≥ 1` is polystochastic. -/
theorem IsPolystochastic.kroneckerProd {d n₁ n₂ : ℕ}
    {A : Hypermatrix d (Fin n₁) ℝ} {B : Hypermatrix d (Fin n₂) ℝ}
    (hA : A.IsPolystochastic) (hB : B.IsPolystochastic) (hn₁ : 1 ≤ n₁) (hn₂ : 1 ≤ n₂) :
    IsPolystochastic (Papers.arxiv_2303_17278.kroneckerProd A B) := by
  have h := IsKStochastic.kroneckerProd ((isPolystochastic_iff A).mp hA)
    ((isPolystochastic_iff B).mp hB) hn₁ hn₂
  have hmax : max 1 1 = 1 := rfl
  simp only [hmax, Nat.cast_one, sub_self, zpow_zero, mul_one, one_smul] at h
  exact (isPolystochastic_iff _).mpr h

/-- **Counterexample for distinct orders in Theorem 2**: for non-degenerate distinct orders
`n₁ = 2` and `n₂ = 3` in dimension `d = 2`, no single base `c : ℝ` independent of `(k₁, k₂)`
makes `(c ^ ((k₁ + k₂ : ℤ) - 2 * max k₁ k₂)) • (A ⊗ B)` a `max k₁ k₂`-stochastic hypermatrix
for all `k₁`-stochastic `A` and `k₂`-stochastic `B`. -/
theorem kroneckerProd_stochastic_distinct_order_counterexample :
    ∃ (d n₁ n₂ : ℕ), 2 ≤ n₁ ∧ 2 ≤ n₂ ∧ n₁ ≠ n₂ ∧
      ∀ c : ℝ,
        ∃ (k₁ k₂ : ℕ) (A : Hypermatrix d (Fin n₁) ℝ) (B : Hypermatrix d (Fin n₂) ℝ),
          A.IsKStochastic k₁ ∧ B.IsKStochastic k₂ ∧
            ¬ IsKStochastic (max k₁ k₂)
              ((c ^ ((k₁ + k₂ : ℤ) - 2 * max k₁ k₂)) •
                Papers.arxiv_2303_17278.kroneckerProd A B) := by
  let A₁ : Hypermatrix 2 (Fin 2) ℝ := uniformMatrix 2 2
  let A₂ : Hypermatrix 2 (Fin 2) ℝ := (2 : ℝ)⁻¹ • uniformMatrix 2 2
  let B₁ : Hypermatrix 2 (Fin 3) ℝ := uniformMatrix 2 3
  let B₂ : Hypermatrix 2 (Fin 3) ℝ := (3 : ℝ)⁻¹ • uniformMatrix 2 3
  have hA₁ : A₁.IsKStochastic 1 :=
    (isPolystochastic_iff A₁).mp (isPolystochastic_uniform (by decide) (by decide))
  have hA₂ : A₂.IsKStochastic 2 := by
    simpa [A₂, A₁] using hA₁.smul_inv_card (by decide) (by decide)
  have hB₁ : B₁.IsKStochastic 1 :=
    (isPolystochastic_iff B₁).mp (isPolystochastic_uniform (by decide) (by decide))
  have hB₂ : B₂.IsKStochastic 2 := by
    simpa [B₂, B₁] using hB₁.smul_inv_card (by decide) (by decide)
  have hpf : planeFinset (∅ : Finset (Fin 2)) (fun _ : (∅ : Finset (Fin 2)) ↦ (0 : Fin (2 * 3))) =
      Finset.univ := by ext γ; simp [mem_planeFinset_iff]
  refine ⟨2, 2, 3, by decide, by decide, by decide, fun c ↦ ?_⟩
  by_cases hc : c = 3
  · refine ⟨1, 2, A₁, B₂, hA₁, hB₂, fun hstoc ↦ ?_⟩
    have hsum := ((isKStochastic_iff (max 1 2) _).mp hstoc).2.2 ∅ (by decide) (fun _ ↦ 0)
    rw [hpf] at hsum
    simp only [hc, Pi.smul_apply, smul_eq_mul, kroneckerProd_apply, A₁, B₂, uniformMatrix_apply,
      Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul] at hsum
    norm_num at hsum
  · refine ⟨2, 1, A₂, B₁, hA₂, hB₁, fun hstoc ↦ ?_⟩
    have hsum := ((isKStochastic_iff (max 2 1) _).mp hstoc).2.2 ∅ (by decide) (fun _ ↦ 0)
    rw [hpf] at hsum
    simp only [Pi.smul_apply, smul_eq_mul, kroneckerProd_apply, A₂, B₁, uniformMatrix_apply,
      Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul] at hsum
    have hexp : ((2 : ℕ) : ℤ) + ((1 : ℕ) : ℤ) - 2 * ((max 2 1 : ℕ) : ℤ) = -1 := by decide
    rw [hexp, zpow_neg_one] at hsum
    push_cast at hsum
    have h1 : c⁻¹ * 3 = 1 := by linarith
    by_cases h0 : c = 0
    · subst h0; norm_num at h1
    · apply hc
      field_simp at h1
      linarith

end KroneckerStochastic

/-! ### Theorem 3: Contraction of `k`-stochastic hypermatrices -/

section ContractStochastic

/-- **Theorem 3**: If `A` is a `d`-dimensional `k`-stochastic hypermatrix of order `n` (`1 ≤ n`)
and `S : Finset (Fin d)` satisfies `k + S.card ≤ d`, then `(n : ℝ)⁻¹ • contract S A` is a
`(d - S.card)`-dimensional `k`-stochastic hypermatrix of order `n`. -/
theorem IsKStochastic.contract {d n k : ℕ} {A : Hypermatrix d (Fin n) ℝ}
    (hA : A.IsKStochastic k) (hn : 1 ≤ n) {S : Finset (Fin d)} (hkS : k + S.card ≤ d) :
    IsKStochastic k (((n : ℝ)⁻¹ • Papers.arxiv_2303_17278.contract S A)) := by
  rcases (isKStochastic_iff k A).mp hA with ⟨_, hAnn, hsum⟩
  have hnonneg : IsNonneg (((n : ℝ)⁻¹ • Papers.arxiv_2303_17278.contract S A)) :=
    IsNonneg.smul (inv_nonneg.mpr (Nat.cast_nonneg n)) fun β ↦
      Finset.sum_nonneg fun i _ ↦ hAnn _
  refine (isKStochastic_iff k _).mpr ⟨by omega, hnonneg, fun F hF x₀ ↦ ?_⟩
  let emb : Fin (d - S.card) ↪ Fin d :=
    ⟨fun m ↦ (complOrderIso S m).1, fun _ _ h ↦ (complOrderIso S).injective (Subtype.ext h)⟩
  let F' : Finset (Fin d) := S ∪ F.map emb
  have hdisj : Disjoint S (F.map emb) := by
    rw [Finset.disjoint_left]
    rintro s hs hmap; rcases Finset.mem_map.mp hmap with ⟨m, -, rfl⟩
    exact mem_complFinset_iff.mp (complOrderIso S m).2 hs
  have hF' : F'.card = d - k := by
    rw [Finset.card_union_of_disjoint hdisj, Finset.card_map, hF]; omega
  let x' (i : Fin n) : F' → Fin n := fun p ↦
    if hp : p.1 ∈ S then i
    else x₀ ⟨(complOrderIso S).symm ⟨p.1, mem_complFinset_iff.mpr hp⟩, by
      rcases Finset.mem_map.mp ((Finset.mem_union.mp p.2).resolve_left hp) with ⟨m, hm, hmp⟩
      have hmeq : m = (complOrderIso S).symm ⟨p.1, mem_complFinset_iff.mpr hp⟩ :=
        (complOrderIso S).injective (Subtype.ext (hmp.trans (complOrderIso_symm_val S hp).symm))
      rwa [← hmeq]⟩
  have hx'_emb : ∀ (i : Fin n) (q : F) (hq : emb q.1 ∈ F'), x' i ⟨emb q.1, hq⟩ = x₀ q := by
    intro i q hq
    have hnotS : emb q.1 ∉ S := mem_complFinset_iff.mp (complOrderIso S q.1).2
    dsimp [x']; simp only [hnotS, ↓reduceDIte]
    have hsub : (⟨emb q.1, mem_complFinset_iff.mpr hnotS⟩ : complFinset S) = complOrderIso S q.1 :=
      Subtype.ext rfl
    exact congrArg x₀ (Subtype.ext
      ((congrArg (fun u : complFinset S ↦ (complOrderIso S).symm u) hsub).trans
        (OrderIso.symm_apply_apply (complOrderIso S) q.1)))
  simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, contract_apply]
  rw [Finset.sum_comm]
  have hinner : ∀ i : Fin n,
      ∑ β ∈ planeFinset F x₀, A (splitInsert S (fun _ ↦ i) β) = 1 := by
    intro i
    rw [← hsum F' hF' (x' i)]
    refine Finset.sum_bij (fun β _ ↦ splitInsert S (fun _ ↦ i) β)
      (fun β hβ ↦ mem_planeFinset_iff.mpr fun p ↦ ?_)
      (fun _ _ _ _ h ↦ funext fun m ↦ by
        have hm := congrFun h (complOrderIso S m).1
        simpa only [splitInsert_apply_complOrderIso] using hm)
      (fun α hα ↦ ⟨fun m ↦ α (complOrderIso S m).1,
        mem_planeFinset_iff.mpr fun q ↦ ?_, funext fun l ↦ ?_⟩)
      (fun _ _ ↦ rfl)
    · by_cases hp : p.1 ∈ S
      · rw [splitInsert_apply_of_mem S _ _ hp]; dsimp [x']; simp only [hp, ↓reduceDIte]
      · rcases Finset.mem_map.mp ((Finset.mem_union.mp p.2).resolve_left hp) with ⟨m, hm, hmp⟩
        have hp_eq : p = ⟨emb m,
            Finset.mem_union_right _ (Finset.mem_map.mpr ⟨m, hm, rfl⟩)⟩ := Subtype.ext hmp.symm
        rw [hp_eq, hx'_emb i ⟨m, hm⟩]
        change splitInsert S (fun _ ↦ i) β (complOrderIso S m).1 = x₀ ⟨m, hm⟩
        rw [splitInsert_apply_complOrderIso]
        exact (mem_planeFinset_iff.mp hβ) ⟨m, hm⟩
    · have hqF' : emb q.1 ∈ F' :=
        Finset.mem_union_right _ (Finset.mem_map.mpr ⟨q.1, q.2, rfl⟩)
      have h1 := (mem_planeFinset_iff.mp hα) ⟨emb q.1, hqF'⟩
      rwa [hx'_emb i q hqF'] at h1
    · by_cases hl : l ∈ S
      · rw [splitInsert_apply_of_mem S _ _ hl]
        have h1 := (mem_planeFinset_iff.mp hα) ⟨l, Finset.mem_union_left _ hl⟩
        dsimp [x'] at h1; simp only [hl, ↓reduceDIte] at h1; exact h1.symm
      · rw [splitInsert_apply_of_notMem S _ _ hl, complOrderIso_symm_val S hl]
  simp_rw [hinner, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  exact inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (by omega))

end ContractStochastic

/-! ### Theorem 4: Projection of `k`-stochastic hypermatrices -/

section ProjectStochastic

/-- **Theorem 4 (first case, `S.card < k`)**: If `A` is a `d`-dimensional `k`-stochastic
hypermatrix of order `n` and `S : Finset (Fin d)` satisfies `S.card < k`, then `project S A` is a
`(d - S.card)`-dimensional `(k - S.card)`-stochastic hypermatrix of order `n`. -/
theorem IsKStochastic.project_of_card_lt {d n k : ℕ} {A : Hypermatrix d (Fin n) ℝ}
    (hA : A.IsKStochastic k) {S : Finset (Fin d)} (hSk : S.card < k) :
    IsKStochastic (k - S.card) (Papers.arxiv_2303_17278.project S A) := by
  rcases (isKStochastic_iff k A).mp hA with ⟨hkd, hAnn, hsum⟩
  refine (isKStochastic_iff (k - S.card) _).mpr ⟨by omega,
    fun β ↦ Finset.sum_nonneg fun x _ ↦ hAnn _, fun F hF x₀ ↦ ?_⟩
  let emb : Fin (d - S.card) ↪ Fin d :=
    ⟨fun m ↦ (complOrderIso S m).1, fun _ _ h ↦ (complOrderIso S).injective (Subtype.ext h)⟩
  let F' : Finset (Fin d) := F.map emb
  have hF' : F'.card = d - k := by rw [Finset.card_map, hF]; omega
  have hnotS : ∀ p : F', p.1 ∉ S := fun p ↦ by
    rcases Finset.mem_map.mp p.2 with ⟨m, -, hm⟩; rw [← hm]
    exact mem_complFinset_iff.mp (complOrderIso S m).2
  let x' : F' → Fin n := fun p ↦
    x₀ ⟨(complOrderIso S).symm ⟨p.1, mem_complFinset_iff.mpr (hnotS p)⟩, by
      rcases Finset.mem_map.mp p.2 with ⟨m, hm, hmp⟩
      have hmeq : m = (complOrderIso S).symm ⟨p.1, mem_complFinset_iff.mpr (hnotS p)⟩ :=
        (complOrderIso S).injective
          (Subtype.ext (hmp.trans (complOrderIso_symm_val S (hnotS p)).symm))
      rwa [← hmeq]⟩
  have hx'_emb : ∀ (q : F) (hq : emb q.1 ∈ F'), x' ⟨emb q.1, hq⟩ = x₀ q := by
    intro q hq; dsimp [x']
    have hsub :
        (⟨emb q.1, mem_complFinset_iff.mpr (hnotS ⟨emb q.1, hq⟩)⟩ : complFinset S) =
          complOrderIso S q.1 := Subtype.ext rfl
    exact congrArg x₀ (Subtype.ext
      ((congrArg (fun u : complFinset S ↦ (complOrderIso S).symm u) hsub).trans
        (OrderIso.symm_apply_apply (complOrderIso S) q.1)))
  simp only [project_apply]
  rw [← Finset.sum_product', ← hsum F' hF' x']
  refine Finset.sum_bij (fun p _ ↦ splitInsert S p.2 p.1)
    (fun p hp ↦ mem_planeFinset_iff.mpr fun q ↦ ?_)
    (fun _ _ _ _ h ↦ Prod.ext
      (funext fun m ↦ by
        have hm := congrFun h (complOrderIso S m).1
        simpa only [splitInsert_apply_complOrderIso] using hm)
      (funext fun s ↦ by
        have hs := congrFun h s.1
        simpa only [splitInsert_apply_of_mem S _ _ s.2] using hs))
    (fun α hα ↦ ⟨(fun m ↦ α (complOrderIso S m).1, fun s : S ↦ α s.1),
      Finset.mem_product.mpr ⟨mem_planeFinset_iff.mpr fun q ↦ ?_, Finset.mem_univ _⟩,
      funext fun l ↦ ?_⟩)
    (fun _ _ ↦ rfl)
  · rcases Finset.mem_map.mp q.2 with ⟨m, hm, hmq⟩
    have hq_eq : q = ⟨emb m, Finset.mem_map.mpr ⟨m, hm, rfl⟩⟩ := Subtype.ext hmq.symm
    rw [hq_eq, hx'_emb ⟨m, hm⟩]
    change splitInsert S p.2 p.1 (complOrderIso S m).1 = x₀ ⟨m, hm⟩
    rw [splitInsert_apply_complOrderIso]
    exact (mem_planeFinset_iff.mp (Finset.mem_product.mp hp).1) ⟨m, hm⟩
  · have hqF' : emb q.1 ∈ F' := Finset.mem_map.mpr ⟨q.1, q.2, rfl⟩
    have h1 := (mem_planeFinset_iff.mp hα) ⟨emb q.1, hqF'⟩
    rwa [hx'_emb q hqF'] at h1
  · by_cases hl : l ∈ S
    · rw [splitInsert_apply_of_mem S _ _ hl]
    · dsimp; rw [splitInsert_apply_of_notMem S _ _ hl, complOrderIso_symm_val S hl]

/-- **Theorem 4 (second case, `k ≤ S.card ≤ d`)**: If `A` is a `d`-dimensional `k`-stochastic
hypermatrix of order `n` (`1 ≤ n`) and `S : Finset (Fin d)` satisfies `k ≤ S.card` and
`S.card ≤ d`, then `project S A = (n ^ (S.card - k + 1)) • J_n^{d - S.card}`. -/
theorem IsKStochastic.project_of_le_card {d n k : ℕ} {A : Hypermatrix d (Fin n) ℝ}
    (hA : A.IsKStochastic k) (hn : 1 ≤ n) {S : Finset (Fin d)}
    (hkS : k ≤ S.card) (hSd : S.card ≤ d) :
    Papers.arxiv_2303_17278.project S A =
      ((n : ℝ) ^ (S.card - k + 1)) • uniformMatrix (d - S.card) n := by
  funext β
  simp only [project_apply, Pi.smul_apply, smul_eq_mul, uniformMatrix_apply]
  let F : Finset (Fin d) := complFinset S
  have hF : F.card = d - S.card := card_complFinset S
  let x₀ : F → Fin n := fun p ↦ β ((complOrderIso S).symm p)
  have hsum_eq : ∑ x : S → Fin n, A (splitInsert S x β) = ∑ α ∈ planeFinset F x₀, A α := by
    refine Finset.sum_bij (fun x _ ↦ splitInsert S x β)
      (fun x _ ↦ mem_planeFinset_iff.mpr fun p ↦
        splitInsert_apply_of_notMem S _ _ (mem_complFinset_iff.mp p.2))
      (fun _ _ _ _ h ↦ funext fun s ↦ by
        have hs := congrFun h s.1; simpa only [splitInsert_apply_of_mem S _ _ s.2] using hs)
      (fun α hα ↦ ⟨fun s : S ↦ α s.1, Finset.mem_univ _, funext fun l ↦ ?_⟩)
      (fun _ _ ↦ rfl)
    by_cases hl : l ∈ S
    · rw [splitInsert_apply_of_mem S _ _ hl]
    · rw [splitInsert_apply_of_notMem S _ _ hl]
      exact ((mem_planeFinset_iff.mp hα) ⟨l, mem_complFinset_iff.mpr hl⟩).symm
  rw [hsum_eq, hA.sum_planeFinset hkS hSd hF x₀, pow_succ]
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [mul_assoc, mul_inv_cancel₀ hn0, mul_one]

end ProjectStochastic

/-! ### Theorem 5 and Proposition 14: Dot product of stochastic hypermatrices -/

section DotStochastic

/-- **Theorem 5 (general degrees)**: If `A` is `d₁`-dimensional `k₁`-stochastic (`1 ≤ d₁, 1 ≤ n`),
`B` is `d₂`-dimensional `k₂`-stochastic (`1 ≤ d₂`), and `r = max (k₁ + d₂) (k₂ + d₁) ≤ d₁ + d₂ - 2`,
then `n ^ (k₁ + k₂ - r - 1) • (A · B)` is `(d₁ + d₂ - 2)`-dimensional `r`-stochastic. -/
theorem IsKStochastic.dotProd {d₁ d₂ n k₁ k₂ : ℕ}
    {A : Hypermatrix d₁ (Fin n) ℝ} {B : Hypermatrix d₂ (Fin n) ℝ}
    (hA : A.IsKStochastic k₁) (hB : B.IsKStochastic k₂)
    (hd₁ : 1 ≤ d₁) (hd₂ : 1 ≤ d₂) (hn : 1 ≤ n)
    (hr : max (k₁ + d₂) (k₂ + d₁) ≤ d₁ + d₂ - 2) :
    IsKStochastic (max (k₁ + d₂) (k₂ + d₁))
      (((n : ℝ) ^ ((k₁ + k₂ : ℤ) - max (k₁ + d₂) (k₂ + d₁) - 1)) •
        Papers.arxiv_2303_17278.dotProd A B) := by
  set r : ℕ := max (k₁ + d₂) (k₂ + d₁)
  have hmax : max (d₁ + k₂) (d₂ + k₁) = r := by dsimp [r]; omega
  have hOuter :
      IsKStochastic r
        (((n : ℝ) ^ ((k₁ + k₂ : ℤ) - r)) • Papers.arxiv_2303_17278.outerProd A B) := by
    simpa only [hmax, Nat.cast_max] using IsKStochastic.outerProd hA hB hn
  let S := dotProdPair (⟨d₁ - 1, by omega⟩ : Fin d₁) (⟨0, by omega⟩ : Fin d₂)
  have hS : S.card = 2 := card_dotProdPair _ _
  have hCon := IsKStochastic.finCongr (by omega : d₁ + d₂ - S.card = d₁ + d₂ - 2)
    (IsKStochastic.contract hOuter hn (by omega : r + S.card ≤ d₁ + d₂))
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have heq :
      (fun γ : Fin (d₁ + d₂ - 2) → Fin n ↦
        ((n : ℝ)⁻¹ • Papers.arxiv_2303_17278.contract S
          (((n : ℝ) ^ ((k₁ + k₂ : ℤ) - r)) • Papers.arxiv_2303_17278.outerProd A B))
          (γ ∘ _root_.finCongr (by omega))) =
      ((n : ℝ) ^ ((k₁ + k₂ : ℤ) - r - 1)) • Papers.arxiv_2303_17278.dotProd A B := by
    funext γ
    simp only [Pi.smul_apply, smul_eq_mul, contract_smul, dotProd_def]
    split_ifs with h
    swap
    · exact absurd ⟨hd₁, hd₂⟩ h
    simp only [dotProdAt_def]; rw [zpow_sub_one₀ hn0]; ring
  rwa [heq] at hCon

/-- **Theorem 5 (polystochastic case)**: If `A` (`1 ≤ d₁`) and `B` (`1 ≤ d₂`) are polystochastic
hypermatrices of order `n` with `3 ≤ d₁ + d₂`, then `A · B` is polystochastic. -/
theorem IsPolystochastic.dotProd {d₁ d₂ n : ℕ}
    {A : Hypermatrix d₁ (Fin n) ℝ} {B : Hypermatrix d₂ (Fin n) ℝ}
    (hA : A.IsPolystochastic) (hB : B.IsPolystochastic)
    (hd₁ : 1 ≤ d₁) (hd₂ : 1 ≤ d₂) (hd : 3 ≤ d₁ + d₂) :
    IsPolystochastic (Papers.arxiv_2303_17278.dotProd A B) := by
  rcases (isKStochastic_iff 1 A).mp ((isPolystochastic_iff A).mp hA) with ⟨-, hAnn, _⟩
  rcases (isKStochastic_iff 1 B).mp ((isPolystochastic_iff B).mp hB) with ⟨-, hBnn, _⟩
  have hnonneg : IsNonneg (Papers.arxiv_2303_17278.dotProd A B) := fun γ ↦ by
    rw [dotProd_apply_of_pos hd₁ hd₂]
    exact Finset.sum_nonneg fun k _ ↦ mul_nonneg (hAnn _) (hBnn _)
  refine (isPolystochastic_iff _).mpr ((isKStochastic_iff 1 _).mpr ⟨by omega, hnonneg, ?_⟩)
  intro F hF x₀
  have hcompl_card : (complFinset F).card = 1 := by
    rw [card_complFinset, hF]
    omega
  obtain ⟨l₀, hl₀⟩ := Finset.card_eq_one.mp hcompl_card
  have hl₀_notMem : l₀ ∉ F := by
    have : l₀ ∈ complFinset F := by simp [hl₀]
    exact mem_complFinset_iff.mp this
  have hmem_of_ne : ∀ l : Fin (d₁ + d₂ - 2), l ≠ l₀ → l ∈ F := fun l hne ↦ by
    by_contra hnot
    have hmem : l ∈ complFinset F := mem_complFinset_iff.mpr hnot
    rw [hl₀, Finset.mem_singleton] at hmem
    exact hne hmem
  have hline_gen : ∀ {m : ℕ} (M : Hypermatrix m (Fin n) ℝ) (hM : M.IsPolystochastic)
      (emb : Fin m → Fin (d₁ + d₂ - 2)) (hemb : Function.Injective emb)
      (a₀ : Fin m) (ha₀ : emb a₀ = l₀),
      ∑ γ ∈ planeFinset F x₀, M (γ ∘ emb) = 1 := by
    intro m M hM emb hemb a₀ ha₀
    rw [sum_planeFinset_comp_of_compl_eq_singleton hl₀ x₀ emb hemb a₀ ha₀ M]
    exact ((isKStochastic_iff 1 M).mp ((isPolystochastic_iff M).mp hM)).2.2 _
      (by rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]) _
  have hl₀_lt : l₀.1 < d₁ + d₂ - 2 := l₀.2
  by_cases hleft : l₀.1 < d₁ - 1
  · have hd₁2 : 2 ≤ d₁ := by omega
    let β₀ : Fin (d₂ - 1) → Fin n := fun j ↦
      have hj_lt : j.1 < d₂ - 1 := j.2
      x₀ ⟨⟨(d₁ - 1) + j.1, by omega⟩, hmem_of_ne _ (by
        intro h; have hv := congrArg Fin.val h; dsimp at hv; omega)⟩
    have hsum_eq :
        ∑ γ ∈ planeFinset F x₀, Papers.arxiv_2303_17278.dotProd A B γ =
          ∑ k : Fin n,
            (∑ γ ∈ planeFinset F x₀,
              A (Fin.snoc (fun i : Fin (d₁ - 1) ↦ γ ⟨i.1, by omega⟩) k ∘
                _root_.finCongr (by omega))) *
            B (Fin.cons k β₀ ∘ _root_.finCongr (by omega)) := by
      simp_rw [dotProd_apply_of_pos hd₁ hd₂]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun γ hγ ↦ ?_
      congr 1
      refine congrArg B (funext fun l ↦ ?_)
      simp only [Function.comp_apply, finCongr_apply]
      refine Fin.cases rfl (fun r ↦ ?_) (Fin.cast (by omega : d₂ = (d₂ - 1) + 1) l)
      simp only [Fin.cons_succ]
      have hr_lt : r.1 < d₂ - 1 := r.2
      exact (mem_planeFinset_iff.mp hγ) ⟨⟨(d₁ - 1) + r.1, by omega⟩,
        hmem_of_ne _ (by intro h; have hv := congrArg Fin.val h; dsimp at hv; omega)⟩
    have hline : ∀ k : Fin n,
        ∑ γ ∈ planeFinset F x₀,
          A (Fin.snoc (fun i : Fin (d₁ - 1) ↦ γ ⟨i.1, by omega⟩) k ∘
            _root_.finCongr (by omega)) = 1 := by
      intro k
      let A_k : Hypermatrix (d₁ - 1) (Fin n) ℝ := fun α ↦
        A (Fin.snoc α k ∘ _root_.finCongr (by omega))
      have hAk : A_k.IsPolystochastic := by
        have hA' := IsKStochastic.finCongr (by omega : d₁ = (d₁ - 1) + 1)
          ((isPolystochastic_iff A).mp hA)
        exact (isPolystochastic_iff A_k).mpr (IsKStochastic.slice_last hA' (by omega) k)
      exact hline_gen A_k hAk (fun i : Fin (d₁ - 1) ↦ ⟨i.1, by omega⟩)
        (fun _ _ h ↦ Fin.ext (by have hv := congrArg Fin.val h; dsimp at hv; exact hv))
        ⟨l₀.1, hleft⟩ (Fin.ext rfl)
    rw [hsum_eq]
    simp_rw [hline, one_mul]
    exact IsPolystochastic.sum_cons (IsPolystochastic.finCongr (by omega : d₂ = (d₂ - 1) + 1) hB) β₀
  · have hd₂2 : 2 ≤ d₂ := by omega
    let r₀ : Fin (d₂ - 1) := ⟨l₀.1 - (d₁ - 1), by omega⟩
    let α₀ : Fin (d₁ - 1) → Fin n := fun i ↦
      have hi_lt : i.1 < d₁ - 1 := i.2
      x₀ ⟨⟨i.1, by omega⟩, hmem_of_ne _ (by
        intro h; have hv := congrArg Fin.val h; dsimp at hv; omega)⟩
    have hsum_eq :
        ∑ γ ∈ planeFinset F x₀, Papers.arxiv_2303_17278.dotProd A B γ =
          ∑ k : Fin n,
            A (Fin.snoc α₀ k ∘ _root_.finCongr (by omega)) *
            (∑ γ ∈ planeFinset F x₀,
              B (Fin.cons k (fun j : Fin (d₂ - 1) ↦ γ ⟨(d₁ - 1) + j.1, by omega⟩) ∘
                _root_.finCongr (by omega))) := by
      simp_rw [dotProd_apply_of_pos hd₁ hd₂]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun γ hγ ↦ ?_
      congr 1
      refine congrArg A (funext fun l ↦ ?_)
      simp only [Function.comp_apply, finCongr_apply]
      refine Fin.lastCases (by simp) (fun r ↦ ?_) (Fin.cast (by omega : d₁ = (d₁ - 1) + 1) l)
      simp only [Fin.snoc_castSucc]
      have hr_lt : r.1 < d₁ - 1 := r.2
      exact (mem_planeFinset_iff.mp hγ) ⟨⟨r.1, by omega⟩,
        hmem_of_ne _ (by intro h; have hv := congrArg Fin.val h; dsimp at hv; omega)⟩
    have hline : ∀ k : Fin n,
        ∑ γ ∈ planeFinset F x₀,
          B (Fin.cons k (fun j : Fin (d₂ - 1) ↦ γ ⟨(d₁ - 1) + j.1, by omega⟩) ∘
            _root_.finCongr (by omega)) = 1 := by
      intro k
      let B_k : Hypermatrix (d₂ - 1) (Fin n) ℝ := fun β ↦
        B (Fin.cons k β ∘ _root_.finCongr (by omega))
      have hBk : B_k.IsPolystochastic := by
        have hB' := IsKStochastic.finCongr (by omega : d₂ = (d₂ - 1) + 1)
          ((isPolystochastic_iff B).mp hB)
        exact (isPolystochastic_iff B_k).mpr (IsKStochastic.slice_zero hB' (by omega) k)
      exact hline_gen B_k hBk (fun j : Fin (d₂ - 1) ↦ ⟨(d₁ - 1) + j.1, by omega⟩)
        (fun _ _ h ↦ Fin.ext (by have hv := congrArg Fin.val h; dsimp at hv; omega))
        r₀ (Fin.ext (by dsimp [r₀]; omega))
    rw [hsum_eq]
    simp_rw [hline, mul_one]
    exact IsPolystochastic.sum_snoc (IsPolystochastic.finCongr (by omega : d₁ = (d₁ - 1) + 1) hA) α₀

/-- **Child–Wanless counterexample (Section 3, line 444)**: explicit `2`-dimensional
`2`-stochastic matrices `A` and `B` of order `2` with `dotProd A B = 0`, refuting the claim
that `dotProd A B` is `max (k₁ + d₂) (k₂ + d₁) - 2`-stochastic. -/
theorem child_wanless_dotProd_counterexample :
    ∃ (A B : Hypermatrix 2 (Fin 2) ℝ),
      A.IsKStochastic 2 ∧ B.IsKStochastic 2 ∧ Papers.arxiv_2303_17278.dotProd A B = 0 ∧
        ∀ r : ℕ, ¬ IsKStochastic r (Papers.arxiv_2303_17278.dotProd A B) := by
  let A : Hypermatrix 2 (Fin 2) ℝ := fun α ↦ if α 0 = 0 ∧ α 1 = 0 then 1 else 0
  let B : Hypermatrix 2 (Fin 2) ℝ := fun β ↦ if β 0 = 1 ∧ β 1 = 1 then 1 else 0
  have hA : A.IsKStochastic 2 := by
    refine (isKStochastic_iff 2 A).mpr ⟨le_rfl, fun α ↦ by dsimp [A]; split_ifs <;> norm_num, ?_⟩
    intro F hF x₀
    have hFe : F = ∅ := Finset.card_eq_zero.mp (by simpa using hF)
    subst hFe
    have hpf : planeFinset (∅ : Finset (Fin 2)) x₀ = Finset.univ := by
      ext α; simp [mem_planeFinset_iff]
    rw [hpf, Finset.sum_eq_single ![0, 0]]
    · simp [A]
    · intro α _ hne
      have hnot : ¬ (α 0 = 0 ∧ α 1 = 0) :=
        fun ⟨h0, h1⟩ ↦ hne (funext fun l ↦ by fin_cases l <;> simp [h0, h1])
      simp [A, hnot]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hB : B.IsKStochastic 2 := by
    refine (isKStochastic_iff 2 B).mpr ⟨le_rfl, fun β ↦ by dsimp [B]; split_ifs <;> norm_num, ?_⟩
    intro F hF x₀
    have hFe : F = ∅ := Finset.card_eq_zero.mp (by simpa using hF)
    subst hFe
    have hpf : planeFinset (∅ : Finset (Fin 2)) x₀ = Finset.univ := by
      ext β; simp [mem_planeFinset_iff]
    rw [hpf, Finset.sum_eq_single ![1, 1]]
    · simp [B]
    · intro β _ hne
      have hnot : ¬ (β 0 = 1 ∧ β 1 = 1) :=
        fun ⟨h0, h1⟩ ↦ hne (funext fun l ↦ by fin_cases l <;> simp [h0, h1])
      simp [B, hnot]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hdot : Papers.arxiv_2303_17278.dotProd A B = 0 := by
    funext γ
    simp only [dotProd_apply_of_pos (by decide : 1 ≤ 2) (by decide : 1 ≤ 2),
      Fin.sum_univ_two, Function.comp_apply, finCongr_apply, Fin.cast_zero,
      Pi.zero_apply, A, B]
    have hc1 : Fin.cast (by omega : 2 = (2 - 1) + 1) (1 : Fin 2) = (1 : Fin ((2 - 1) + 1)) := rfl
    have hs1 : (Fin.snoc (fun i : Fin 1 ↦ γ ⟨i.1, by omega⟩) (1 : Fin 2) : Fin 2 → Fin 2) 1 = 1 :=
      Fin.snoc_last _ _
    rw [hc1, hs1]; simp
  refine ⟨A, B, hA, hB, hdot, fun r hr ↦ ?_⟩
  rw [hdot] at hr
  rcases (isKStochastic_iff r (0 : Hypermatrix 2 (Fin 2) ℝ)).mp hr with ⟨hr2, -, hsum⟩
  obtain ⟨F, -, hF⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset (Fin 2)))
    (by simp : 2 - r ≤ (Finset.univ : Finset (Fin 2)).card)
  have h0 := hsum F hF (fun _ ↦ 0)
  simp at h0

/-- **Proposition 14 (right uniform factor)**: If `A` is a `d`-dimensional polystochastic
hypermatrix of order `n` (`1 ≤ d`) and `1 ≤ t`, then `A · J_n^t = J_n^{d + t - 2}`. -/
theorem IsPolystochastic.dotProd_uniformMatrix {d t n : ℕ}
    {A : Hypermatrix d (Fin n) ℝ} (hA : A.IsPolystochastic)
    (hd : 1 ≤ d) (ht : 1 ≤ t) :
    Papers.arxiv_2303_17278.dotProd A (uniformMatrix t n) = uniformMatrix (d + t - 2) n := by
  funext γ
  rw [dotProd_apply_of_pos hd ht, uniformMatrix_apply]
  simp_rw [uniformMatrix_apply, ← Finset.sum_mul]
  have hA' := IsPolystochastic.finCongr (by omega : d = (d - 1) + 1) hA
  rw [IsPolystochastic.sum_snoc hA' (fun i : Fin (d - 1) ↦ γ ⟨i.1, by omega⟩), one_mul]

/-- **Proposition 14 (left uniform factor)**: If `A` is a `d`-dimensional polystochastic
hypermatrix of order `n` (`1 ≤ d`) and `1 ≤ t`, then `J_n^t · A = J_n^{t + d - 2}`. -/
theorem IsPolystochastic.uniformMatrix_dotProd {d t n : ℕ}
    {A : Hypermatrix d (Fin n) ℝ} (hA : A.IsPolystochastic)
    (hd : 1 ≤ d) (ht : 1 ≤ t) :
    Papers.arxiv_2303_17278.dotProd (uniformMatrix t n) A = uniformMatrix (t + d - 2) n := by
  funext γ
  rw [dotProd_apply_of_pos ht hd, uniformMatrix_apply]
  simp_rw [uniformMatrix_apply, ← Finset.mul_sum]
  have hA' := IsPolystochastic.finCongr (by omega : d = (d - 1) + 1) hA
  rw [IsPolystochastic.sum_cons hA' (fun j : Fin (d - 1) ↦ γ ⟨(t - 1) + j.1, by omega⟩), mul_one]

end DotStochastic

/-! ### Theorem 6 and Proposition 15: Circle product of polystochastic hypermatrices -/

section CircleStochastic

/-- **Proposition 15 (left uniform factor)**: If `A` is a `d`-dimensional polystochastic
hypermatrix of order `n` (`1 ≤ d`) and `1 ≤ t`, then `J_n^t ∘ A = J_n^{(t - 1)(d - 1) + 1}`. -/
theorem IsPolystochastic.uniformMatrix_circleProd {d t n : ℕ}
    {A : Hypermatrix d (Fin n) ℝ} (hA : A.IsPolystochastic)
    (hd : 1 ≤ d) (ht : 1 ≤ t) :
    Papers.arxiv_2303_17278.circleProd (uniformMatrix t n) A =
      uniformMatrix ((t - 1) * (d - 1) + 1) n := by
  funext γ
  rw [circleProd_apply ht hd, uniformMatrix_apply]
  simp_rw [uniformMatrix_apply, ← Finset.mul_sum]
  have hA' := IsPolystochastic.finCongr (by omega : d = (d - 1) + 1) hA
  have hprod_sum :
      (∑ m : Fin (t - 1) → Fin n,
        ∏ j : Fin (t - 1),
          A (Fin.cons (m j) (fun l : Fin (d - 1) ↦ γ (finProdFinEquiv (j, l)).succ) ∘
            _root_.finCongr (by omega))) =
      ∏ j : Fin (t - 1),
        ∑ k : Fin n,
          A (Fin.cons k (fun l : Fin (d - 1) ↦ γ (finProdFinEquiv (j, l)).succ) ∘
            _root_.finCongr (by omega)) :=
    (Fintype.prod_sum (fun (j : Fin (t - 1)) (k : Fin n) ↦
      A (Fin.cons k (fun l : Fin (d - 1) ↦ γ (finProdFinEquiv (j, l)).succ) ∘
        _root_.finCongr (by omega)))).symm
  rw [hprod_sum]; simp_rw [IsPolystochastic.sum_cons hA']; simp

/-- **Proposition 15 (right uniform factor)**: If `A` is a `d`-dimensional polystochastic
hypermatrix of order `n` (`2 ≤ d`) and `1 ≤ t`, then
`A ∘ J_n^t = J_n^{(d - 1)(t - 1) + 1}`. -/
theorem IsPolystochastic.circleProd_uniformMatrix {d t n : ℕ}
    {A : Hypermatrix d (Fin n) ℝ} (hA : A.IsPolystochastic)
    (hd : 2 ≤ d) (ht : 1 ≤ t) :
    Papers.arxiv_2303_17278.circleProd A (uniformMatrix t n) =
      uniformMatrix ((d - 1) * (t - 1) + 1) n := by
  by_cases hn : 1 ≤ n
  · funext γ
    rw [circleProd_apply (by omega : 1 ≤ d) ht, uniformMatrix_apply]
    simp_rw [uniformMatrix_apply, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      ← Finset.sum_mul]
    let A₀ : Hypermatrix (d - 1) (Fin n) ℝ :=
      fun m ↦ A (Fin.cons (γ 0) m ∘ _root_.finCongr (by omega))
    have hA₀ : IsKStochastic 1 A₀ :=
      IsKStochastic.slice_zero (IsKStochastic.finCongr (by omega : d = (d - 1) + 1)
        ((isPolystochastic_iff A).mp hA)) (by omega) (γ 0)
    have hsum_top :=
      hA₀.sum_planeFinset (F := ∅) (by omega : 1 ≤ d - 1) le_rfl (by simp) (fun _ ↦ γ 0)
    have hpf : planeFinset (∅ : Finset (Fin (d - 1))) (fun _ : (∅ : Finset (Fin (d - 1))) ↦ γ 0) =
        Finset.univ := by ext m; simp [mem_planeFinset_iff]
    rw [hpf] at hsum_top
    dsimp only [A₀] at hsum_top
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hpow : (d - 1 - 1) + 1 = d - 1 := by omega
    rw [hsum_top, inv_pow, mul_inv_eq_iff_eq_mul₀ (pow_ne_zero _ hn0), eq_inv_mul_iff_mul_eq₀ hn0,
      ← pow_succ', hpow]
  · have hn0 : n = 0 := by omega
    subst hn0
    funext γ
    exact Fin.elim0 (γ 0)

/-- **Proposition 15 (`d = 1` right uniform factor)**: When `d = 1` and `1 ≤ t`, the circle
product `A ∘ J_n^t` performs zero contractions and therefore equals `A` (`fun γ ↦ A (fun _ ↦ γ 0)`)
rather than `J_n^1`. -/
theorem circleProd_uniformMatrix_dim_one {t n : ℕ} (ht : 1 ≤ t)
    (A : Hypermatrix 1 (Fin n) ℝ) :
    Papers.arxiv_2303_17278.circleProd A (uniformMatrix t n) =
      fun γ ↦ A (fun _ ↦ γ 0) := by
  funext γ
  rw [circleProd_apply le_rfl ht, Finset.sum_eq_single Fin.elim0]
  · rw [Finset.prod_eq_one fun j _ ↦ Fin.elim0 j, mul_one]
    exact congrArg A (funext fun l ↦ by rw [Fin.eq_zero l]; rfl)
  · intro m _ hm
    exact absurd (funext fun i ↦ Fin.elim0 i) hm
  · intro h
    exact absurd (Finset.mem_univ Fin.elim0) h

/-- **Counterexample to the first identity of Proposition 15 when `d = 1`**: for `n = 2`, `1 ≤ t`,
and the `1`-dimensional polystochastic vector `A = (1, 0)`,
`A ∘ J_2^t = A ≠ J_2^{(1 - 1)(t - 1) + 1}`. -/
theorem prop15_right_dim_one_counterexample {t : ℕ} (ht : 1 ≤ t) :
    ∃ A : Hypermatrix 1 (Fin 2) ℝ,
      A.IsPolystochastic ∧
      Papers.arxiv_2303_17278.circleProd A (uniformMatrix t 2) ≠
        uniformMatrix ((1 - 1) * (t - 1) + 1) 2 := by
  let A : Hypermatrix 1 (Fin 2) ℝ := fun α ↦ if α 0 = 0 then 1 else 0
  have hA : A.IsPolystochastic := by
    refine (isPolystochastic_iff A).mpr ((isKStochastic_iff 1 A).mpr
      ⟨le_rfl, fun α ↦ by dsimp [A]; split_ifs <;> norm_num, fun F hF x₀ ↦ ?_⟩)
    have hFe : F = ∅ := Finset.card_eq_zero.mp (by simpa using hF)
    subst hFe
    have hpf : planeFinset (∅ : Finset (Fin 1)) x₀ = Finset.univ := by
      ext α; simp [mem_planeFinset_iff]
    rw [hpf, ← Equiv.sum_comp (Equiv.funUnique (Fin 1) (Fin 2)).symm]
    simp [A, Fin.sum_univ_two]
  refine ⟨A, hA, fun h ↦ ?_⟩
  have h0 := congrFun h (fun _ ↦ 0)
  rw [circleProd_uniformMatrix_dim_one ht, uniformMatrix_apply] at h0
  norm_num [A] at h0

private theorem generalMulTensor_isPolystochastic {r₁ r₂ n : ℕ}
    {A : Hypermatrix (r₁ + 1) (Fin n) ℝ} {B : Hypermatrix (r₂ + 1) (Fin n) ℝ}
    (hA : A.IsPolystochastic) (hB : B.IsPolystochastic) (hn : 1 ≤ n) :
    IsPolystochastic (generalMulTensor A B) := by
  rcases r₂ with _ | r₂
  · rcases (isKStochastic_iff 1 A).mp ((isPolystochastic_iff A).mp hA) with ⟨-, hAnn, _⟩
    rcases (isKStochastic_iff 1 B).mp ((isPolystochastic_iff B).mp hB) with ⟨-, hBnn, _⟩
    refine (isPolystochastic_iff _).mpr ((isKStochastic_iff 1 _).mpr
      ⟨Nat.succ_pos _, fun γ ↦ by
        simp only [generalMulTensor_apply, generalMul_def]
        exact Finset.sum_nonneg fun _ _ ↦
          mul_nonneg (hAnn _) (Finset.prod_nonneg fun _ _ ↦ hBnn _), ?_⟩)
    intro F hF x₀
    have hFe : F = ∅ := Finset.card_eq_zero.mp (by simpa using hF)
    subst hFe
    have hpf : planeFinset (∅ : Finset (Fin (r₁ * 0 + 1))) x₀ = Finset.univ := by
      ext γ; simp [mem_planeFinset_iff]
    rw [hpf]
    change ∑ α : Fin 1 → Fin n, generalMulTensor A B α = 1
    let e1 : Fin n ≃ (Fin 1 → Fin n) :=
      { toFun := fun i _ ↦ i
        invFun := fun α ↦ α 0
        left_inv := fun _ ↦ rfl
        right_inv := fun α ↦ funext fun l ↦ by rw [Fin.eq_zero l] }
    rw [← Equiv.sum_comp e1]
    have hterm : ∀ i : Fin n,
        generalMulTensor A B (e1 i) =
          ∑ m : Fin r₁ → Fin n, A (Fin.cons i m) *
            ∏ j : Fin r₁, B (Fin.cons (m j) Fin.elim0) := by
      intro i
      dsimp only [e1]
      simp only [generalMulTensor_apply, generalMul_def]
      refine Finset.sum_congr rfl fun m _ ↦ congrArg (A (Fin.cons i m) * ·) ?_
      refine Finset.prod_congr rfl fun j _ ↦ congrArg B ?_
      funext l; rw [Fin.eq_zero l]; rfl
    simp_rw [hterm]
    rw [Finset.sum_comm]
    have hinner : ∀ m : Fin r₁ → Fin n,
        (∑ i : Fin n, A (Fin.cons i m) * ∏ j : Fin r₁, B (Fin.cons (m j) Fin.elim0)) =
          ∏ j : Fin r₁, B (Fin.cons (m j) Fin.elim0) := fun m ↦ by
      rw [← Finset.sum_mul, IsPolystochastic.sum_cons hA m, one_mul]
    simp_rw [hinner]
    rw [(Fintype.prod_sum (fun (_ : Fin r₁) (k : Fin n) ↦ B (Fin.cons k Fin.elim0))).symm]
    simp_rw [IsPolystochastic.sum_cons hB Fin.elim0]
    exact Finset.prod_const_one
  · have hr₂ : 1 ≤ r₂ + 1 := Nat.succ_pos r₂
    induction r₁ with
    | zero =>
      rcases (isKStochastic_iff 1 A).mp ((isPolystochastic_iff A).mp hA) with ⟨-, hAnn, _⟩
      refine (isPolystochastic_iff _).mpr ((isKStochastic_iff 1 _).mpr
        ⟨by omega, fun γ ↦ by
          simp only [generalMulTensor_apply, generalMul_def, Fintype.prod_empty, mul_one]
          exact Finset.sum_nonneg fun _ _ ↦ hAnn _, ?_⟩)
      intro F hF x₀
      have hFe : F = ∅ := Finset.card_eq_zero.mp (by simpa using hF)
      subst hFe
      have hpf : planeFinset (∅ : Finset (Fin (0 * (r₂ + 1) + 1))) x₀ = Finset.univ := by
        ext γ; simp [mem_planeFinset_iff]
      rw [hpf]
      simp only [generalMulTensor_apply, generalMul_def, Fintype.prod_empty, mul_one]
      let e0 : Fin n ≃ (Fin (0 * (r₂ + 1) + 1) → Fin n) :=
        (Equiv.funUnique (Fin 1) (Fin n)).symm.trans
          (Equiv.piCongrLeft' (fun _ ↦ Fin n)
            (_root_.finCongr (by omega : 1 = 0 * (r₂ + 1) + 1)))
      rw [← Equiv.sum_comp e0, ← IsPolystochastic.sum_cons hA default]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Fintype.sum_unique]
      exact congrArg A (funext fun l ↦ by fin_cases l; rfl)
    | succ r₁ ih =>
      rcases (isKStochastic_iff 1 A).mp ((isPolystochastic_iff A).mp hA) with ⟨-, hAnn, _⟩
      rcases (isKStochastic_iff 1 B).mp ((isPolystochastic_iff B).mp hB) with ⟨-, hBnn, _⟩
      have hnonneg : IsNonneg (generalMulTensor A B) := fun γ ↦ by
        simp only [generalMulTensor_apply, generalMul_def]
        exact Finset.sum_nonneg fun m _ ↦
          mul_nonneg (hAnn _) (Finset.prod_nonneg fun j _ ↦ hBnn _)
      refine (isPolystochastic_iff _).mpr ((isKStochastic_iff 1 _).mpr
        ⟨Nat.succ_pos _, hnonneg, fun F hF x₀ ↦ ?_⟩)
      have hcompl_card : (complFinset F).card = 1 := by rw [card_complFinset, hF]; omega
      obtain ⟨c₀, hc₀⟩ := Finset.card_eq_one.mp hcompl_card
      have hmem_of_ne : ∀ c : Fin ((r₁ + 1) * (r₂ + 1) + 1), c ≠ c₀ → c ∈ F := fun c hne ↦ by
        by_contra hnot
        have hmem : c ∈ complFinset F := mem_complFinset_iff.mpr hnot
        rw [hc₀, Finset.mem_singleton] at hmem; exact hne hmem
      let A_slice (k : Fin n) : Hypermatrix (r₁ + 1) (Fin n) ℝ := fun α ↦ A (Fin.snoc α k)
      have hA_slice : ∀ k : Fin n, IsPolystochastic (A_slice k) := fun k ↦
        (isPolystochastic_iff _).mpr
          (IsKStochastic.slice_last ((isPolystochastic_iff A).mp hA) (by omega) k)
      let leftIdx : Fin (r₁ * (r₂ + 1) + 1) → Fin ((r₁ + 1) * (r₂ + 1) + 1) :=
        Fin.cases 0 fun p ↦
          let q := finProdFinEquiv.symm p; (finProdFinEquiv (q.1.castSucc, q.2)).succ
      have hleft_inj : Function.Injective leftIdx := by
        intro a b
        refine Fin.cases ?_ (fun pa ↦ ?_) a <;> refine Fin.cases ?_ (fun pb ↦ ?_) b
        · intro _; rfl
        · intro hab; cases hab
        · intro hab; cases hab
        · intro hab
          simp only [leftIdx, Fin.cases_succ, Fin.succ_inj] at hab
          have hq := Prod.mk.inj (finProdFinEquiv.injective hab)
          exact congrArg Fin.succ
            (finProdFinEquiv.symm.injective (Prod.ext (Fin.castSucc_inj.mp hq.1) hq.2))
      let rightIdx : Fin (r₂ + 1) → Fin ((r₁ + 1) * (r₂ + 1) + 1) := fun l ↦
        (finProdFinEquiv (Fin.last r₁, l)).succ
      have hright_inj : Function.Injective rightIdx := fun _ _ h ↦
        congrArg Prod.snd (finProdFinEquiv.injective (Fin.succ_inj.mp h))
      have hdisj_lr : ∀ a l, leftIdx a ≠ rightIdx l := by
        intro a l
        refine Fin.cases (fun h ↦ by cases h) (fun pa h ↦ ?_) a
        simp only [leftIdx, rightIdx, Fin.cases_succ, Fin.succ_inj] at h
        exact Fin.castSucc_ne_last _ (congrArg Prod.fst (finProdFinEquiv.injective h))
      have hsplit_term : ∀ (γ : Fin ((r₁ + 1) * (r₂ + 1) + 1) → Fin n),
          generalMulTensor A B γ =
            ∑ k : Fin n,
              generalMulTensor (A_slice k) B (γ ∘ leftIdx) * B (Fin.cons k (γ ∘ rightIdx)) := by
        intro γ
        simp only [generalMulTensor_apply, generalMul_def]
        let e : (Fin n × (Fin r₁ → Fin n)) ≃ (Fin (r₁ + 1) → Fin n) :=
          { toFun := fun p ↦ Fin.snoc p.2 p.1
            invFun := fun m ↦ (m (Fin.last r₁), Fin.init m)
            left_inv := fun p ↦ Prod.ext (by simp) (funext fun j ↦ by simp [Fin.init])
            right_inv := fun m ↦ Fin.snoc_init_self m }
        rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun m' _ ↦ ?_
        rw [Fin.prod_univ_castSucc]
        have hmid : ∀ j : Fin r₁,
            (fun l ↦ γ (leftIdx (finProdFinEquiv (j, l)).succ)) =
            (fun l ↦ γ (finProdFinEquiv (j.castSucc, l)).succ) := fun j ↦ funext fun l ↦ by
          simp only [leftIdx, Fin.cases_succ, Equiv.symm_apply_apply]
        have hA_idx :
            (Fin.cons (γ 0) (Fin.snoc m' k) : Fin ((r₁ + 1) + 1) → Fin n) =
            Fin.snoc (α := fun _ ↦ Fin n) (Fin.cons (γ (leftIdx 0)) m') k := by
          funext l
          refine Fin.lastCases (by simp [Fin.snoc_last]) (fun i ↦ ?_) l
          refine Fin.cases rfl (fun j ↦ ?_) i
          calc
            Fin.cons (α := fun _ ↦ Fin n) (γ 0) (Fin.snoc m' k) j.castSucc.succ =
                Fin.snoc (α := fun _ ↦ Fin n) m' k j.castSucc :=
              Fin.cons_succ (α := fun _ ↦ Fin n) _ _ _
            _ = m' j := Fin.snoc_castSucc (α := fun _ ↦ Fin n) _ _ _
            _ = Fin.cons (α := fun _ ↦ Fin n) (γ (leftIdx 0)) m' j.succ :=
                (Fin.cons_succ (α := fun _ ↦ Fin n) _ _ _).symm
            _ = Fin.snoc (α := fun _ ↦ Fin n) (Fin.cons (γ (leftIdx 0)) m') k j.succ.castSucc :=
                (Fin.snoc_castSucc (α := fun _ ↦ Fin n) _ _ _).symm
        have hlast : (fun l ↦ γ (finProdFinEquiv (Fin.last r₁, l)).succ) = γ ∘ rightIdx := rfl
        dsimp [e, A_slice]; rw [hA_idx, Fin.snoc_last, hlast]
        simp_rw [Fin.snoc_castSucc, hmid]; ring
      have hline_gen : ∀ {m : ℕ} (M : Hypermatrix m (Fin n) ℝ) (hM : M.IsPolystochastic)
          (emb : Fin m → Fin ((r₁ + 1) * (r₂ + 1) + 1)) (hemb : Function.Injective emb)
          (a₀ : Fin m) (ha₀ : emb a₀ = c₀),
          ∑ γ ∈ planeFinset F x₀, M (γ ∘ emb) = 1 := by
        intro m M hM emb hemb a₀ ha₀
        rw [sum_planeFinset_comp_of_compl_eq_singleton hc₀ x₀ emb hemb a₀ ha₀ M]
        exact ((isKStochastic_iff 1 M).mp ((isPolystochastic_iff M).mp hM)).2.2 _
          (by rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
            Fintype.card_fin]) _
      by_cases hright : ∃ l₀ : Fin (r₂ + 1), rightIdx l₀ = c₀
      · obtain ⟨l₀, rfl⟩ := hright
        let δ₀ : Fin (r₁ * (r₂ + 1) + 1) → Fin n := fun a ↦
          x₀ ⟨leftIdx a, hmem_of_ne _ (hdisj_lr a l₀)⟩
        have hsum_eq : ∑ γ ∈ planeFinset F x₀, generalMulTensor A B γ =
            ∑ k : Fin n,
              generalMulTensor (A_slice k) B δ₀ *
              (∑ γ ∈ planeFinset F x₀, B (Fin.cons k (γ ∘ rightIdx))) := by
          simp_rw [hsplit_term]; rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun γ hγ ↦ ?_
          have hγ_left : γ ∘ leftIdx = δ₀ := funext fun a ↦
            (mem_planeFinset_iff.mp hγ) ⟨leftIdx a, hmem_of_ne _ (hdisj_lr a l₀)⟩
          rw [hγ_left]
        have hB_line : ∀ k : Fin n,
            ∑ γ ∈ planeFinset F x₀, B (Fin.cons k (γ ∘ rightIdx)) = 1 := fun k ↦
          hline_gen (fun β : Fin (r₂ + 1) → Fin n ↦ B (Fin.cons k β))
            ((isPolystochastic_iff _).mpr
              (IsKStochastic.slice_zero ((isPolystochastic_iff B).mp hB) hr₂ k))
            rightIdx hright_inj l₀ rfl
        rw [hsum_eq]; simp_rw [hB_line, mul_one]
        have hlin : ∑ k : Fin n, generalMulTensor (A_slice k) B δ₀ =
            generalMulTensor (fun α ↦ ∑ k : Fin n, A_slice k α) B δ₀ := by
          simp only [generalMulTensor_apply, generalMul_def, Finset.sum_mul]; rw [Finset.sum_comm]
        have hall : (fun α : Fin (r₁ + 1) → Fin n ↦ ∑ k : Fin n, A_slice k α) =
            (n : ℝ) • uniformMatrix (r₁ + 1) n := by
          funext α
          simp only [A_slice, IsPolystochastic.sum_snoc hA α, Pi.smul_apply, smul_eq_mul,
            uniformMatrix_apply]
          exact (mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (by omega))).symm
        rw [hlin, hall]
        have hsmul : generalMulTensor ((n : ℝ) • uniformMatrix (r₁ + 1) n) B δ₀ =
            (n : ℝ) * Papers.arxiv_2303_17278.circleProd (uniformMatrix (r₁ + 1) n) B δ₀ := by
          rw [← circleProd_succ_succ, smul_circleProd, Pi.smul_apply, smul_eq_mul]
        rw [hsmul,
          IsPolystochastic.uniformMatrix_circleProd hB (Nat.succ_pos _) (Nat.succ_pos r₁),
          uniformMatrix_apply]
        exact mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (by omega))
      · push Not at hright
        have hex_left : ∀ c : Fin ((r₁ + 1) * (r₂ + 1) + 1),
            (∀ l : Fin (r₂ + 1), rightIdx l ≠ c) →
            ∃ a₀ : Fin (r₁ * (r₂ + 1) + 1), leftIdx a₀ = c := by
          refine Fin.cases (fun _ ↦ ⟨0, rfl⟩) (fun p hrp ↦ ?_)
          let q := finProdFinEquiv.symm p
          have hq_cases : q.1 = Fin.last r₁ ∨ ∃ j : Fin r₁, q.1 = j.castSucc :=
            Fin.lastCases (Or.inl rfl) (fun j ↦ Or.inr ⟨j, rfl⟩) q.1
          rcases hq_cases with hq1 | ⟨j, hqj⟩
          · exfalso; apply hrp q.2; dsimp [rightIdx]
            have hqpair : (Fin.last r₁, q.2) = q := Prod.ext hq1.symm rfl
            rw [hqpair, finProdFinEquiv.apply_symm_apply]
          · refine ⟨(finProdFinEquiv (j, q.2)).succ, ?_⟩
            simp only [leftIdx, Fin.cases_succ, Equiv.symm_apply_apply]
            have hqpair : (j.castSucc, q.2) = q := Prod.ext hqj.symm rfl
            rw [hqpair, finProdFinEquiv.apply_symm_apply]
        obtain ⟨a₀, rfl⟩ := hex_left c₀ hright
        let β_R : Fin (r₂ + 1) → Fin n := fun l ↦
          x₀ ⟨rightIdx l, hmem_of_ne _ (hdisj_lr a₀ l).symm⟩
        have hsum_eq : ∑ γ ∈ planeFinset F x₀, generalMulTensor A B γ =
            ∑ k : Fin n,
              (∑ γ ∈ planeFinset F x₀, generalMulTensor (A_slice k) B (γ ∘ leftIdx)) *
              B (Fin.cons k β_R) := by
          simp_rw [hsplit_term]; rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun γ hγ ↦ ?_
          have hγ_right : γ ∘ rightIdx = β_R := funext fun l ↦
            (mem_planeFinset_iff.mp hγ) ⟨rightIdx l, hmem_of_ne _ (hdisj_lr a₀ l).symm⟩
          rw [hγ_right]
        have hL_line : ∀ k : Fin n,
            ∑ γ ∈ planeFinset F x₀, generalMulTensor (A_slice k) B (γ ∘ leftIdx) = 1 := fun k ↦
          hline_gen (generalMulTensor (A_slice k) B) (ih (hA_slice k))
            leftIdx hleft_inj a₀ rfl
        rw [hsum_eq]; simp_rw [hL_line, one_mul]
        exact IsPolystochastic.sum_cons hB β_R

/-- **Theorem 6**: If `A` is a `d₁`-dimensional polystochastic hypermatrix of order `n` and `B`
is a `d₂`-dimensional polystochastic hypermatrix of order `n`, then the circle product `A ∘ B` is
polystochastic. -/
theorem IsPolystochastic.circleProd {d₁ d₂ n : ℕ}
    {A : Hypermatrix d₁ (Fin n) ℝ} {B : Hypermatrix d₂ (Fin n) ℝ}
    (hA : A.IsPolystochastic) (hB : B.IsPolystochastic) :
    IsPolystochastic (Papers.arxiv_2303_17278.circleProd A B) := by
  have hd₁ : 1 ≤ d₁ := ((isKStochastic_iff 1 A).mp ((isPolystochastic_iff A).mp hA)).1
  have hd₂ : 1 ≤ d₂ := ((isKStochastic_iff 1 B).mp ((isPolystochastic_iff B).mp hB)).1
  obtain ⟨r₁, rfl⟩ := Nat.exists_eq_add_of_le' hd₁
  obtain ⟨r₂, rfl⟩ := Nat.exists_eq_add_of_le' hd₂
  rw [circleProd_succ_succ]
  by_cases hn : 1 ≤ n
  · exact generalMulTensor_isPolystochastic hA hB hn
  · have hn0 : n = 0 := by omega
    subst hn0
    rcases r₁ with _ | r₁
    · have h0 := IsPolystochastic.sum_cons hA Fin.elim0
      simp at h0
    · rcases r₂ with _ | r₂
      · have h0 := IsPolystochastic.sum_cons hB Fin.elim0
        simp at h0
      · refine (isPolystochastic_iff _).mpr ((isKStochastic_iff 1 _).mpr
          ⟨Nat.succ_pos _, fun γ ↦ Fin.elim0 (γ 0), fun F hF x₀ ↦ ?_⟩)
        have hFpos : 0 < F.card := by
          rw [hF, Nat.add_sub_cancel]
          exact Nat.mul_pos (Nat.succ_pos r₁) (Nat.succ_pos r₂)
        obtain ⟨p, hp⟩ := Finset.card_pos.mp hFpos
        exact Fin.elim0 (x₀ ⟨p, hp⟩)

/-- **Section 3 remark on circle products of `k`-stochastic matrices**: if `A` is `k₁`-stochastic
and `B` is `k₂`-stochastic with `k₁ > 1` or `k₂ > 1`, then `A ∘ B` need not be `k`-stochastic for
any `k : ℕ`. Witnessed in dimension `2`, order `2` with `k₁ = k₂ = 2`, where `A ∘ B = A · B = 0`. -/
theorem circleProd_kStochastic_not_kStochastic_counterexample :
    ∃ (A B : Hypermatrix 2 (Fin 2) ℝ),
      A.IsKStochastic 2 ∧ B.IsKStochastic 2 ∧
        ∀ k : ℕ, ¬ IsKStochastic k (Papers.arxiv_2303_17278.circleProd A B) := by
  rcases child_wanless_dotProd_counterexample with ⟨A, B, hA, hB, -, hnot⟩
  have hcd :
      Papers.arxiv_2303_17278.circleProd A B = Papers.arxiv_2303_17278.dotProd A B := by
    funext γ
    rw [circleProd_apply (by decide : 1 ≤ 2) (by decide : 1 ≤ 2),
      dotProd_apply_of_pos (by decide : 1 ≤ 2) (by decide : 1 ≤ 2)]
    let e : Fin 2 ≃ (Fin (2 - 1) → Fin 2) := (Equiv.funUnique (Fin 1) (Fin 2)).symm
    rw [← Equiv.sum_comp e]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    dsimp only [Nat.reduceSub]
    rw [Fin.prod_univ_one]
    congr 1
    · refine congrArg A (funext fun l ↦ ?_)
      fin_cases l <;> rfl
    · refine congrArg B (funext fun l ↦ ?_)
      fin_cases l <;> rfl
  refine ⟨A, B, hA, hB, ?_⟩
  rwa [hcd]

end CircleStochastic

end Papers.arxiv_2303_17278
