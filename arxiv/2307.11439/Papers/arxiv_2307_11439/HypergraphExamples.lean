module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Stéphane Dartois, Camille Male, and Ion Nechita, "The S_k-circular limit of random tensor
flattenings", arXiv:2307.11439 (v1), https://arxiv.org/abs/2307.11439. Original paper copyright
(c) 2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2307_11439.InjectiveTraces
public import Papers.arxiv_2307_11439.LoomBound

/-!
# Twisted Scalar Covariances and the Untwisted Section 5.3 Example $T_1$

General twisted scalar covariance convergence (`tendsto_phiN_flat_mul_perm_flat`), reusable
strip-hypergraph quotient pairing helpers, and the untwisted 4-edge example $T_1$
(`\label{Sec:Examples}`, Figure `\ref{fig_1_Test_Graph}`).

## Main declarations

- `instDecidablePairTwistMatch`, `tendsto_phiN_flat_mul_perm_flat`, `tendsto_phiN_flat_mul_flat`:
  decidability of `pairTwistMatch` and general twisted scalar covariance limits.
- `strip_quotient_entryTuple_eq_iff`, `strip_quotient_entryTuple_cases`,
  `pair_depClass_factor_eq`, `pair_depClass_weight_eq`: reusable quotient dependence helpers.
- `exampleT1Part`, `exampleT1Part_card`, `entryTuple_exampleT1_pair12_iff`,
  `entryTuple_exampleT1_pair03_iff`, `entryTuple_exampleT1_ne_across`, `tauZero_exampleT1_eq`,
  `tendsto_tauZero_exampleT1`, `tendsto_tauZero_exampleT1_sub_prod_phiN`: Section 5.3 example $T_1$.

## Source correspondence

Formalizes the first part of Section 5.3 (`\label{Sec:Examples}`, Figure `\ref{fig_1_Test_Graph}`)
of `arXiv:2307.11439v1`. (Example $T_2$ is formalized in `TwistedExampleT2`.)

## Formalization Notes

None.
-/

public section

open Filter Finset MeasureTheory
open scoped ComplexConjugate Matrix Topology

namespace Papers.arxiv_2307_11439

section TwistedCovariancesAndT1

/-- Computable decidability of `pairTwistMatch` via permutation equality. -/
scoped instance instDecidablePairTwistMatch (k : ℕ)
    (σ₁ : Equiv.Perm (Fin (2 * k))) (ε₁ : Bool)
    (σ₂ : Equiv.Perm (Fin (2 * k))) (ε₂ : Bool) (η : Equiv.Perm (Fin k)) :
    Decidable (pairTwistMatch k σ₁ ε₁ σ₂ ε₂ η) :=
  decidable_of_iff _ (pairTwistMatch_iff k σ₁ ε₁ σ₂ ε₂ η).symm

private lemma phiN_conjTranspose {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (N k : ℕ)
    (A : Ω → Matrix (Fin k → Fin N) (Fin k → Fin N) ℂ) :
    phiN μ N k (fun ω ↦ (A ω)ᴴ) = star (phiN μ N k A) := by
  rw [phiN_def, phiN_def, Complex.star_def, ← integral_conj]
  refine integral_congr_ae (ae_of_all μ fun ω ↦ ?_)
  dsimp only
  simp [normTrace_def, Matrix.trace_conjTranspose]

/-- General twisted scalar covariance convergence:
$\Phi_N(M_{N,\sigma}^{\varepsilon} U_{N,\eta} M_{N,\sigma'}^{\varepsilon'} U_{N,\eta'}^*)$
converges to the corresponding $(c, c', \overline{c'})$ limit when the twisted permutations match
and $0$ otherwise. -/
theorem tendsto_phiN_flat_mul_perm_flat {Ω : ℕ → Type*} [∀ N, MeasurableSpace (Ω N)]
    {μ : ∀ N, Measure (Ω N)} {k : ℕ} {M : ∀ N, Ω N → (Fin (2 * k) → Fin N) → ℂ}
    {c : ℝ} {c' : ℂ} (hM : IsRandomTensorModel μ k M c c')
    (σ σ' : Equiv.Perm (Fin (2 * k))) (ε ε' : Bool) (η η' : Equiv.Perm (Fin k)) :
    Tendsto (fun N ↦ phiN (μ N) N k (fun ω ↦
        (if ε then (flattening (M N ω) σ)ᴴ else flattening (M N ω) σ) *
          (permMatrix N k η *
            (if ε' then (flattening (M N ω) σ')ᴴ else flattening (M N ω) σ') *
            (permMatrix N k η')ᴴ)))
      atTop (𝓝 (if (if ε then swapPerm k else 1) * σ =
          permGluing η' η * (if ε' then 1 else swapPerm k) * σ' then
        if ε = ε' then (if ε then star c' else c') else (c : ℂ) else 0)) := by
  cases ε <;> cases ε'
  · have hswap : permGluing η' η * swapPerm k = swapPerm k * permGluing η η' :=
      (swapPerm_conj_permGluing η η').symm
    simp only [Bool.false_eq_true, ↓reduceIte, one_mul]
    rw [hswap, mul_assoc]
    exact (tendsto_phiN_mul hM σ (permGluing η η' * σ')).congr fun N ↦ by
      congr 1; funext ω; rw [permMatrix_mul_flattening_mul_conjTranspose]
  · simp only [Bool.false_eq_true, ↓reduceIte, one_mul, mul_one]
    exact (tendsto_phiN_mul_conjTranspose hM σ (permGluing η' η * σ')).congr fun N ↦ by
      congr 1; funext ω
      rw [permMatrix_mul_flattening_conjTranspose_mul_conjTranspose]
  · have hswap : permGluing η' η * swapPerm k = swapPerm k * permGluing η η' :=
      (swapPerm_conj_permGluing η η').symm
    simp only [Bool.true_eq_false, Bool.false_eq_true, ↓reduceIte]
    rw [hswap, mul_assoc]
    have hcond : (swapPerm k * σ = swapPerm k * (permGluing η η' * σ')) ↔
        (permGluing η η' * σ' = σ) :=
      ⟨fun h ↦ (mul_left_cancel h).symm, fun h ↦ by rw [h]⟩
    simp_rw [hcond]
    exact (tendsto_phiN_mul_conjTranspose hM (permGluing η η' * σ') σ).congr fun N ↦ by
      rw [phiN_def, phiN_def]
      refine integral_congr_ae (ae_of_all (μ N) fun ω ↦ ?_)
      dsimp only
      rw [permMatrix_mul_flattening_mul_conjTranspose, normTrace_mul_comm]
  · simp only [↓reduceIte, mul_one]
    have hlim := (Complex.continuous_conj.tendsto _).comp
      (tendsto_phiN_mul hM (permGluing η' η * σ') σ)
    have hlim_eq : (starRingEnd ℂ) (if permGluing η' η * σ' = swapPerm k * σ then c' else 0) =
        if swapPerm k * σ = permGluing η' η * σ' then star c' else 0 := by
      by_cases h : swapPerm k * σ = permGluing η' η * σ'
      · simp [h]
      · simp [h, Ne.symm h]
    rw [hlim_eq] at hlim
    refine hlim.congr fun N ↦ ?_
    rw [Function.comp_apply, ← Complex.star_def, ← phiN_conjTranspose]
    congr 1; funext ω
    rw [Matrix.conjTranspose_mul, permMatrix_mul_flattening_conjTranspose_mul_conjTranspose]

/-- Untwisted covariance convergence ($\eta = \eta' = 1$), matching `pairTwistMatch`. -/
theorem tendsto_phiN_flat_mul_flat {Ω : ℕ → Type*} [∀ N, MeasurableSpace (Ω N)]
    {μ : ∀ N, Measure (Ω N)} {k : ℕ} {M : ∀ N, Ω N → (Fin (2 * k) → Fin N) → ℂ}
    {c : ℝ} {c' : ℂ} (hM : IsRandomTensorModel μ k M c c')
    (σ σ' : Equiv.Perm (Fin (2 * k))) (ε ε' : Bool) :
    Tendsto (fun N ↦ phiN (μ N) N k (fun ω ↦
        (if ε then (flattening (M N ω) σ)ᴴ else flattening (M N ω) σ) *
          (if ε' then (flattening (M N ω) σ')ᴴ else flattening (M N ω) σ')))
      atTop (𝓝 (if pairTwistMatch k σ ε σ' ε' 1 then
        if ε = ε' then (if ε then star c' else c') else (c : ℂ) else 0)) := by
  simpa only [pairTwistMatch_iff, permGluing_one] using
    (tendsto_phiN_flat_mul_perm_flat hM σ σ' ε ε' 1 1).congr fun N ↦ by
      simp only [permMatrix_one, Matrix.conjTranspose_one, one_mul, Matrix.mul_one]

/-- Algebraic characterization of equal entry tuples in a quotient strip hypergraph when two
hyperedges share twisted vertex tuples. -/
theorem strip_quotient_entryTuple_eq_iff {k L : ℕ} [NeZero L]
    (σ : Fin L → Equiv.Perm (Fin (2 * k))) (ε : Fin L → Bool)
    (π : Finpartition (Finset.univ : Finset (Fin k × Fin L))) (a b : Fin L)
    (α β : Equiv.Perm (Fin k))
    (hinj : Function.Injective (joinIdx (((stripHypergraph k L σ ε).quotient π).output a)
      (((stripHypergraph k L σ ε).quotient π).input a)))
    (hout : ((stripHypergraph k L σ ε).quotient π).output b =
      ((stripHypergraph k L σ ε).quotient π).input a ∘ β)
    (hin : ((stripHypergraph k L σ ε).quotient π).input b =
      ((stripHypergraph k L σ ε).quotient π).output a ∘ α) :
    entryTuple ((stripHypergraph k L σ ε).quotient π) a =
        entryTuple ((stripHypergraph k L σ ε).quotient π) b ↔
      (if ε a then swapPerm k else 1) * σ a =
        permGluing α β * (if ε b then 1 else swapPerm k) * σ b := by
  set T := stripHypergraph k L σ ε
  have ha : entryTuple (T.quotient π) a =
      joinIdx ((T.quotient π).output a) ((T.quotient π).input a) ∘
        ((if ε a then swapPerm k else 1) * σ a) := by
    rw [entryTuple_eq_joinIdx, quotient_adj, quotient_perm, stripHypergraph_adj,
      stripHypergraph_perm]
  have hb : entryTuple (T.quotient π) b =
      joinIdx ((T.quotient π).output a) ((T.quotient π).input a) ∘
        (permGluing α β * (if ε b then 1 else swapPerm k) * σ b) := by
    rw [entryTuple_eq_joinIdx, quotient_adj, quotient_perm, stripHypergraph_adj,
      stripHypergraph_perm, hout, hin]
    have hjoin : joinIdx ((T.quotient π).input a ∘ β) ((T.quotient π).output a ∘ α) =
        joinIdx ((T.quotient π).output a) ((T.quotient π).input a) ∘
          (permGluing α β * swapPerm k) := by
      rw [Equiv.Perm.coe_mul, ← Function.comp_assoc, joinIdx_comp_permGluing,
        joinIdx_comp_swapPerm]
    rw [hjoin, Function.comp_assoc]; congr 1; ext r; cases hε : ε b
    · simp [mul_assoc]
    · have hc : permGluing α β * swapPerm k * (swapPerm k * σ b) =
          permGluing α β * 1 * σ b := by
        rw [mul_assoc (permGluing α β), ← mul_assoc (swapPerm k), swapPerm_mul_self,
          one_mul, mul_one]
      exact congrArg (fun g : Equiv.Perm (Fin (2 * k)) ↦ (g r).val) hc
  rw [ha, hb]
  exact ⟨fun heq ↦ Equiv.ext fun r ↦ hinj (congrFun heq r), fun h ↦ by rw [h]⟩

/-- Any slot of `entryTuple` on edge `e` of a quotient strip hypergraph hits column `e` or
`(e + 1) mod L`. -/
theorem strip_quotient_entryTuple_cases {k L : ℕ} [NeZero L]
    (σ : Fin L → Equiv.Perm (Fin (2 * k))) (ε : Fin L → Bool)
    (π : Finpartition (Finset.univ : Finset (Fin k × Fin L))) (e : Fin L) (s : Fin (2 * k)) :
    ∃ r : Fin k,
      (entryTuple ((stripHypergraph k L σ ε).quotient π) e s).1 = π.part (r, e) ∨
      (entryTuple ((stripHypergraph k L σ ε).quotient π) e s).1 =
        π.part (r, ⟨(e.val + 1) % L, Nat.mod_lt _ (NeZero.pos L)⟩) := by
  rw [entryTuple_eq_joinIdx, Function.comp_apply]
  set T := stripHypergraph k L σ ε
  set t := ((if (T.quotient π).adj e then swapPerm k else 1) * (T.quotient π).perm e) s
  by_cases ht : t.val < k
  · have hlt : (⟨t.val, by omega⟩ : Fin (2 * k)) = t := Fin.ext rfl
    have hj : (joinIdx ((T.quotient π).output e) ((T.quotient π).input e) t).1 =
        π.part (⟨t.val, ht⟩, e) := by
      simpa [T, quotient_output, stripHypergraph_output] using
        congrArg Subtype.val ((congrArg (joinIdx ((T.quotient π).output e)
          ((T.quotient π).input e)) hlt.symm).trans (joinIdx_lt _ _ ht))
    exact ⟨⟨t.val, ht⟩, Or.inl hj⟩
  · have hge : (⟨t.val - k + k, by omega⟩ : Fin (2 * k)) = t := Fin.ext (by simp; omega)
    have hj : (joinIdx ((T.quotient π).output e) ((T.quotient π).input e) t).1 =
        π.part (⟨t.val - k, by omega⟩, ⟨(e.val + 1) % L, Nat.mod_lt _ (NeZero.pos L)⟩) := by
      simpa [T, quotient_input, stripHypergraph_input] using
        congrArg Subtype.val ((congrArg (joinIdx ((T.quotient π).output e)
          ((T.quotient π).input e)) hge.symm).trans (joinIdx_ge _ _ (by omega : t.val - k < k)))
    exact ⟨⟨t.val - k, by omega⟩, Or.inr hj⟩

/-- Limiting weight factor of a 2-edge dependence class `{a, b}`. -/
theorem pair_depClass_factor_eq {k : ℕ} {V E : Type*} [DecidableEq V] [Fintype E]
    [DecidableEq E] (T : StarTestHypergraph k V E) (c : ℝ) (c' : ℂ) (cls : Fin (2 * k) → V)
    (a b : E) (hne : a ≠ b) (hedges : depClassEdges T cls = {a, b}) :
    (if (depClassEdges T cls).card = 2 then
        if depClassPosCount T cls = 1 then (c : ℂ)
        else if depClassPosCount T cls = 2 then c'
        else star c'
      else 0) =
      (if T.adj a = T.adj b then (if T.adj a then star c' else c') else (c : ℂ)) := by
  have hcard : (depClassEdges T cls).card = 2 := by rw [hedges, Finset.card_pair hne]
  rw [hcard]
  simp only [↓reduceIte, depClassPosCount_def, hedges]
  cases ha : T.adj a <;> cases hb : T.adj b <;>
    simp [Finset.filter_insert, Finset.filter_singleton, ha, hb, hne]

/-- Finite-$N$ expectation factor of a 2-edge dependence class `{a, b}`. -/
theorem pair_depClass_weight_eq {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) {N : ℕ} (hN : 0 < N) (k : ℕ)
    {V E : Type*} [DecidableEq V] [Fintype E] [DecidableEq E]
    (T : StarTestHypergraph k V E) (M : Ω → (Fin (2 * k) → Fin N) → ℂ)
    (cls : Fin (2 * k) → V) (a b : E) (hne : a ≠ b) (hedges : depClassEdges T cls = {a, b}) :
    (N : ℂ) ^ k *
        ∫ ω, (M ω (fun _ ↦ ⟨0, hN⟩)) ^ (depClassPosCount T cls) *
          star (M ω (fun _ ↦ ⟨0, hN⟩)) ^ (depClassNegCount T cls) ∂μ =
      (N : ℂ) ^ k *
        ∫ ω, (if T.adj a then star (M ω (fun _ ↦ ⟨0, hN⟩)) else M ω (fun _ ↦ ⟨0, hN⟩)) *
          (if T.adj b then star (M ω (fun _ ↦ ⟨0, hN⟩)) else M ω (fun _ ↦ ⟨0, hN⟩)) ∂μ := by
  rw [depClassPosCount_def, depClassNegCount_def, hedges]
  cases ha : T.adj a <;> cases hb : T.adj b <;>
    simp [Finset.filter_insert, Finset.filter_singleton, ha, hb, hne, sq, mul_comm]

private def exampleT1Key (k : ℕ) (p : Fin k × Fin 4) : Fin k × Fin 3 :=
  (p.1, if h3 : p.2.val = 3 then (1 : Fin 3) else ⟨p.2.val, by have := p.2.isLt; omega⟩)

/-- Vertex partition $\pi$ for the untwisted Section 5.3 example $T_1 = T^\pi$, identifying
`(r, 1)` with `(r, 3)` (output of the 2nd hyperedge with input of the 3rd). -/
def exampleT1Part (k : ℕ) : Finpartition (Finset.univ : Finset (Fin k × Fin 4)) :=
  kerPart (exampleT1Key k)

theorem exampleT1Part_def (k : ℕ) :
    exampleT1Part k =
      kerPart (fun p : Fin k × Fin 4 ↦
        (p.1, if h3 : p.2.val = 3 then (1 : Fin 3)
          else ⟨p.2.val, by have := p.2.isLt; omega⟩)) := by
  rw [exampleT1Part]; rfl

@[simp] theorem mem_part_exampleT1Part_iff (k : ℕ) (p q : Fin k × Fin 4) :
    q ∈ (exampleT1Part k).part p ↔
      p.1 = q.1 ∧
        (if h3 : p.2.val = 3 then (1 : Fin 3) else ⟨p.2.val, by have := p.2.isLt; omega⟩) =
          (if h3 : q.2.val = 3 then (1 : Fin 3) else ⟨q.2.val, by have := q.2.isLt; omega⟩) := by
  rw [exampleT1Part, mem_part_kerPart_iff]; exact Prod.ext_iff

/-- Number of quotient vertices of $T_1$: $|V_1^\pi| = 3k$ ($9$ when $k = 3$). -/
theorem exampleT1Part_card (k : ℕ) : (exampleT1Part k).parts.card = 3 * k := by
  rw [exampleT1Part, card_parts_kerPart]
  have himg : Finset.univ.image (exampleT1Key k) = (Finset.univ : Finset (Fin k × Fin 3)) := by
    ext ⟨r, c⟩; simp only [Finset.mem_image, Finset.mem_univ, true_and, iff_true]
    fin_cases c
    · exact ⟨(r, 0), by simp [exampleT1Key]⟩
    · exact ⟨(r, 1), by simp [exampleT1Key]⟩
    · exact ⟨(r, 2), by simp [exampleT1Key]⟩
  rw [himg, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, mul_comm]

private lemma exampleT1Part_part_eq_iff (k : ℕ) (p q : Fin k × Fin 4) :
    (exampleT1Part k).part p = (exampleT1Part k).part q ↔ exampleT1Key k p = exampleT1Key k q := by
  rw [← (exampleT1Part k).mem_part_iff_part_eq_part (Finset.mem_univ _) (Finset.mem_univ _),
    exampleT1Part, mem_part_kerPart_iff, eq_comm]

private lemma exampleT1_joinIdx_inj (k : ℕ) (σ : Fin 4 → Equiv.Perm (Fin (2 * k)))
    (ε : Fin 4 → Bool) (e : Fin 4) (he : e = 0 ∨ e = 1) :
    Function.Injective (joinIdx
      (((stripHypergraph k 4 σ ε).quotient (exampleT1Part k)).output e)
      (((stripHypergraph k 4 σ ε).quotient (exampleT1Part k)).input e)) := by
  rw [joinIdx_injective_iff]
  refine ⟨fun r₁ r₂ h ↦ ?_, fun r₁ r₂ h ↦ ?_, fun r₁ r₂ h ↦ ?_⟩
  · have h' := congrArg Subtype.val h
    simp only [quotient_output, stripHypergraph_output] at h'
    exact congrArg Prod.fst ((exampleT1Part_part_eq_iff k _ _).1 h')
  · have h' := congrArg Subtype.val h
    simp only [quotient_input, stripHypergraph_input] at h'
    exact congrArg Prod.fst ((exampleT1Part_part_eq_iff k _ _).1 h')
  · have h' := congrArg Subtype.val h
    simp only [quotient_output, quotient_input, stripHypergraph_output, stripHypergraph_input] at h'
    have hsnd := congrArg Prod.snd ((exampleT1Part_part_eq_iff k _ _).1 h')
    rcases he with rfl | rfl <;> simp [exampleT1Key] at hsnd

/-- In $T_1$, hyperedges $1$ and $2$ (1-indexed $2$ and $3$) lie in the same dependence class iff
`pairTwistMatch k (σ 1) (ε 1) (σ 2) (ε 2) 1`. -/
theorem entryTuple_exampleT1_pair12_iff (k : ℕ) (σ : Fin 4 → Equiv.Perm (Fin (2 * k)))
    (ε : Fin 4 → Bool) :
    entryTuple ((stripHypergraph k 4 σ ε).quotient (exampleT1Part k)) 1 =
        entryTuple ((stripHypergraph k 4 σ ε).quotient (exampleT1Part k)) 2 ↔
      pairTwistMatch k (σ 1) (ε 1) (σ 2) (ε 2) 1 := by
  rw [pairTwistMatch_iff]
  simpa only [permGluing_one] using
    strip_quotient_entryTuple_eq_iff σ ε (exampleT1Part k) 1 2 1 1
      (exampleT1_joinIdx_inj k σ ε 1 (Or.inr rfl))
      (funext fun r ↦ by
        simp only [quotient_output, quotient_input, stripHypergraph_output, stripHypergraph_input,
          Function.comp_apply, Equiv.Perm.coe_one, id_eq]
        exact Subtype.ext ((exampleT1Part_part_eq_iff k _ _).2 (by simp [exampleT1Key])))
      (funext fun r ↦ by
        simp only [quotient_output, quotient_input, stripHypergraph_output, stripHypergraph_input,
          Function.comp_apply, Equiv.Perm.coe_one, id_eq]
        exact Subtype.ext ((exampleT1Part_part_eq_iff k _ _).2 (by simp [exampleT1Key])))

/-- In $T_1$, hyperedges $0$ and $3$ (1-indexed $1$ and $4$) lie in the same dependence class iff
`pairTwistMatch k (σ 0) (ε 0) (σ 3) (ε 3) 1`. -/
theorem entryTuple_exampleT1_pair03_iff (k : ℕ) (σ : Fin 4 → Equiv.Perm (Fin (2 * k)))
    (ε : Fin 4 → Bool) :
    entryTuple ((stripHypergraph k 4 σ ε).quotient (exampleT1Part k)) 0 =
        entryTuple ((stripHypergraph k 4 σ ε).quotient (exampleT1Part k)) 3 ↔
      pairTwistMatch k (σ 0) (ε 0) (σ 3) (ε 3) 1 := by
  rw [pairTwistMatch_iff]
  simpa only [permGluing_one] using
    strip_quotient_entryTuple_eq_iff σ ε (exampleT1Part k) 0 3 1 1
      (exampleT1_joinIdx_inj k σ ε 0 (Or.inl rfl))
      (funext fun r ↦ by
        simp only [quotient_output, quotient_input, stripHypergraph_output, stripHypergraph_input,
          Function.comp_apply, Equiv.Perm.coe_one, id_eq]
        exact Subtype.ext ((exampleT1Part_part_eq_iff k _ _).2 (by simp [exampleT1Key])))
      (funext fun r ↦ by
        simp only [quotient_output, quotient_input, stripHypergraph_output, stripHypergraph_input,
          Function.comp_apply, Equiv.Perm.coe_one, id_eq]
        exact Subtype.ext ((exampleT1Part_part_eq_iff k _ _).2 (by simp [exampleT1Key])))

/-- For $k \ge 1$, hyperedges in $\{0, 3\}$ and $\{1, 2\}$ of $T_1$ never lie in the same
dependence class. -/
theorem entryTuple_exampleT1_ne_across {k : ℕ} (hk : 1 ≤ k)
    (σ : Fin 4 → Equiv.Perm (Fin (2 * k))) (ε : Fin 4 → Bool)
    {a b : Fin 4} (ha : a = 0 ∨ a = 3) (hb : b = 1 ∨ b = 2) :
    entryTuple ((stripHypergraph k 4 σ ε).quotient (exampleT1Part k)) a ≠
      entryTuple ((stripHypergraph k 4 σ ε).quotient (exampleT1Part k)) b := by
  intro heq
  set T₁ := (stripHypergraph k 4 σ ε).quotient (exampleT1Part k)
  have hzero : ∃ s : Fin (2 * k),
      (entryTuple T₁ a s).1 = (exampleT1Part k).part (⟨0, hk⟩, 0) := by
    rcases ha with rfl | rfl
    · refine ⟨((if ε 0 then swapPerm k else 1) * σ 0)⁻¹ ⟨0, by omega⟩, ?_⟩
      rw [entryTuple_eq_joinIdx, Function.comp_apply, quotient_adj, quotient_perm,
        stripHypergraph_adj, stripHypergraph_perm, Equiv.Perm.inv_def, Equiv.apply_symm_apply,
        joinIdx_lt _ _ hk]
      simp [T₁, quotient_output, stripHypergraph_output]
    · refine ⟨((if ε 3 then swapPerm k else 1) * σ 3)⁻¹ ⟨0 + k, by omega⟩, ?_⟩
      rw [entryTuple_eq_joinIdx, Function.comp_apply, quotient_adj, quotient_perm,
        stripHypergraph_adj, stripHypergraph_perm, Equiv.Perm.inv_def, Equiv.apply_symm_apply,
        joinIdx_ge _ _ hk]
      simp [T₁, quotient_input, stripHypergraph_input]
  obtain ⟨s, hs⟩ := hzero
  have hsb := congrArg Subtype.val (congrFun heq s)
  rw [hs] at hsb
  obtain ⟨r, hr⟩ := strip_quotient_entryTuple_cases σ ε (exampleT1Part k) b s
  rcases hb with rfl | rfl <;> rcases hr with hr | hr <;>
    rw [hr, exampleT1Part_part_eq_iff] at hsb <;>
    have hsnd := congrArg Prod.snd hsb <;> simp [exampleT1Key] at hsnd

private lemma exampleT1_depClasses_of_match {k : ℕ} (hk : 1 ≤ k)
    (σ : Fin 4 → Equiv.Perm (Fin (2 * k))) (ε : Fin 4 → Bool)
    (hm : pairTwistMatch k (σ 1) (ε 1) (σ 2) (ε 2) 1 ∧
      pairTwistMatch k (σ 0) (ε 0) (σ 3) (ε 3) 1) :
    let T₁ := (stripHypergraph k 4 σ ε).quotient (exampleT1Part k)
    entryTuple T₁ 0 ≠ entryTuple T₁ 1 ∧
      depClasses T₁ = {entryTuple T₁ 0, entryTuple T₁ 1} ∧
      depClassEdges T₁ (entryTuple T₁ 0) = {0, 3} ∧
      depClassEdges T₁ (entryTuple T₁ 1) = {1, 2} := by
  set T₁ := (stripHypergraph k 4 σ ε).quotient (exampleT1Part k)
  have h12 := (entryTuple_exampleT1_pair12_iff k σ ε).2 hm.1
  have h03 := (entryTuple_exampleT1_pair03_iff k σ ε).2 hm.2
  have hne01 := entryTuple_exampleT1_ne_across hk σ ε (Or.inl rfl) (Or.inl rfl)
  refine ⟨hne01, ?_, ?_, ?_⟩
  · ext cls; simp only [mem_depClasses_iff, Finset.mem_insert, Finset.mem_singleton]
    refine ⟨fun ⟨e, he⟩ ↦ ?_, fun h ↦ h.elim (fun h ↦ ⟨0, h.symm⟩) (fun h ↦ ⟨1, h.symm⟩)⟩
    fin_cases e <;> [exact Or.inl he.symm; exact Or.inr he.symm;
      exact Or.inr (h12.trans he).symm; exact Or.inl (h03.trans he).symm]
  · ext e; simp only [mem_depClassEdges_iff, Finset.mem_insert, Finset.mem_singleton]
    fin_cases e
    · simp
    · exact iff_of_false hne01.symm (by decide)
    · exact iff_of_false (entryTuple_exampleT1_ne_across hk σ ε (Or.inl rfl) (Or.inr rfl)).symm
        (by decide)
    · exact iff_of_true h03.symm (by decide)
  · ext e; simp only [mem_depClassEdges_iff, Finset.mem_insert, Finset.mem_singleton]
    fin_cases e
    · exact iff_of_false hne01 (by decide)
    · simp
    · exact iff_of_true h12.symm (by decide)
    · exact iff_of_false (entryTuple_exampleT1_ne_across hk σ ε (Or.inr rfl) (Or.inl rfl))
        (by decide)

private lemma exampleT1_card_one_of_not_match {k : ℕ} (hk : 1 ≤ k)
    (σ : Fin 4 → Equiv.Perm (Fin (2 * k))) (ε : Fin 4 → Bool)
    (hm : ¬ (pairTwistMatch k (σ 1) (ε 1) (σ 2) (ε 2) 1 ∧
      pairTwistMatch k (σ 0) (ε 0) (σ 3) (ε 3) 1)) :
    let T₁ := (stripHypergraph k 4 σ ε).quotient (exampleT1Part k)
    ∃ cls ∈ depClasses T₁, (depClassEdges T₁ cls).card = 1 := by
  set T₁ := (stripHypergraph k 4 σ ε).quotient (exampleT1Part k)
  rw [not_and_or] at hm
  rcases hm with hn12 | hn03
  · refine ⟨entryTuple T₁ 1, (mem_depClasses_iff T₁ _).2 ⟨1, rfl⟩, ?_⟩
    have he1 : depClassEdges T₁ (entryTuple T₁ 1) = {1} := by
      ext e; simp only [mem_depClassEdges_iff, Finset.mem_singleton]
      fin_cases e
      · exact iff_of_false (entryTuple_exampleT1_ne_across hk σ ε (Or.inl rfl) (Or.inl rfl))
          (by decide)
      · simp
      · exact iff_of_false
          (fun h ↦ hn12 ((entryTuple_exampleT1_pair12_iff k σ ε).1 h.symm)) (by decide)
      · exact iff_of_false (entryTuple_exampleT1_ne_across hk σ ε (Or.inr rfl) (Or.inl rfl))
          (by decide)
    rw [he1, Finset.card_singleton]
  · refine ⟨entryTuple T₁ 0, (mem_depClasses_iff T₁ _).2 ⟨0, rfl⟩, ?_⟩
    have he0 : depClassEdges T₁ (entryTuple T₁ 0) = {0} := by
      ext e; simp only [mem_depClassEdges_iff, Finset.mem_singleton]
      fin_cases e
      · simp
      · exact iff_of_false (entryTuple_exampleT1_ne_across hk σ ε (Or.inl rfl) (Or.inl rfl)).symm
          (by decide)
      · exact iff_of_false (entryTuple_exampleT1_ne_across hk σ ε (Or.inl rfl) (Or.inr rfl)).symm
          (by decide)
      · exact iff_of_false
          (fun h ↦ hn03 ((entryTuple_exampleT1_pair03_iff k σ ε).1 h.symm)) (by decide)
    rw [he0, Finset.card_singleton]

/-- Exact finite-$N$ formula for $\tau_N^0[T_1]$ (`\label{Sec:Examples}`,
`tensor-hyper.tex:1016-1017`). -/
theorem tauZero_exampleT1_eq {Ω : ℕ → Type*} [∀ N, MeasurableSpace (Ω N)]
    {μ : ∀ N, Measure (Ω N)} {k : ℕ} (hk : 1 ≤ k)
    {M : ∀ N, Ω N → (Fin (2 * k) → Fin N) → ℂ} {c : ℝ} {c' : ℂ}
    (hM : IsRandomTensorModel μ k M c c') (σ : Fin 4 → Equiv.Perm (Fin (2 * k)))
    (ε : Fin 4 → Bool) (N : ℕ) :
    tauZero (μ N) N k ((stripHypergraph k 4 σ ε).quotient (exampleT1Part k)) (M N) =
      if hN : 0 < N then
        if pairTwistMatch k (σ 1) (ε 1) (σ 2) (ε 2) 1 ∧
            pairTwistMatch k (σ 0) (ε 0) (σ 3) (ε 3) 1 then
          ((N : ℂ) ^ (3 * k))⁻¹ * (Nat.descFactorial N (3 * k) : ℂ) *
            ((N : ℂ) ^ k * ∫ ω,
              (if ε 1 then star (M N ω (fun _ ↦ ⟨0, hN⟩)) else M N ω (fun _ ↦ ⟨0, hN⟩)) *
                (if ε 2 then star (M N ω (fun _ ↦ ⟨0, hN⟩)) else M N ω (fun _ ↦ ⟨0, hN⟩)) ∂(μ N)) *
            ((N : ℂ) ^ k * ∫ ω,
              (if ε 0 then star (M N ω (fun _ ↦ ⟨0, hN⟩)) else M N ω (fun _ ↦ ⟨0, hN⟩)) *
                (if ε 3 then star (M N ω (fun _ ↦ ⟨0, hN⟩)) else M N ω (fun _ ↦ ⟨0, hN⟩)) ∂(μ N))
        else 0
      else 0 := by
  set T₁ := (stripHypergraph k 4 σ ε).quotient (exampleT1Part k)
  have : Nonempty (Fin k × Fin 4) := ⟨(⟨0, hk⟩, 0)⟩
  have : Nonempty (exampleT1Part k).parts :=
    ⟨⟨(exampleT1Part k).part (⟨0, hk⟩, 0), (exampleT1Part k).part_mem.2 (Finset.mem_univ _)⟩⟩
  by_cases hN : 0 < N
  · simp only [hN, ↓reduceDIte]
    by_cases hm : pairTwistMatch k (σ 1) (ε 1) (σ 2) (ε 2) 1 ∧
        pairTwistMatch k (σ 0) (ε 0) (σ 3) (ε 3) 1
    · simp only [hm.1, hm.2, and_self, ↓reduceIte]
      obtain ⟨hne01, hdeps, he0, he1⟩ := exampleT1_depClasses_of_match hk σ ε hm
      rw [tauZero_quotient_eq_hypergraphWeight hM _ (exampleT1Part k) N, exampleT1Part_card,
        hypergraphWeight_pos _ hN, hdeps, Finset.card_pair hne01, Finset.prod_pair hne01,
        pair_depClass_weight_eq (μ N) hN k T₁ (M N) (entryTuple T₁ 0) 0 3 (by decide) he0,
        pair_depClass_weight_eq (μ N) hN k T₁ (M N) (entryTuple T₁ 1) 1 2 (by decide) he1]
      have hadj : ∀ e, T₁.adj e = ε e := fun e ↦ by simp [T₁]
      simp only [hadj]; ring
    · simp only [hm, ↓reduceIte]
      exact tauZero_eq_zero_of_card_one hM T₁ (exampleT1_card_one_of_not_match hk σ ε hm) N
  · have hN0 : N = 0 := by omega
    subst hN0
    simp only [lt_irrefl, ↓reduceDIte]
    rw [tauZero_quotient_eq_hypergraphWeight hM _ (exampleT1Part k) 0, hypergraphWeight_zero,
      mul_zero]

/-- Convergence of $\tau_N^0[T_1]$ to the product of the two scalar covariance limits
(`tensor-hyper.tex:1019-1026`). -/
theorem tendsto_tauZero_exampleT1 {Ω : ℕ → Type*} [∀ N, MeasurableSpace (Ω N)]
    {μ : ∀ N, Measure (Ω N)} {k : ℕ} (hk : 1 ≤ k)
    {M : ∀ N, Ω N → (Fin (2 * k) → Fin N) → ℂ} {c : ℝ} {c' : ℂ}
    (hM : IsRandomTensorModel μ k M c c') (σ : Fin 4 → Equiv.Perm (Fin (2 * k)))
    (ε : Fin 4 → Bool) :
    Tendsto (fun N ↦ tauZero (μ N) N k ((stripHypergraph k 4 σ ε).quotient (exampleT1Part k)) (M N))
      atTop
      (𝓝 ((if pairTwistMatch k (σ 1) (ε 1) (σ 2) (ε 2) 1 then
          if ε 1 = ε 2 then (if ε 1 then star c' else c') else (c : ℂ) else 0) *
        (if pairTwistMatch k (σ 0) (ε 0) (σ 3) (ε 3) 1 then
          if ε 0 = ε 3 then (if ε 0 then star c' else c') else (c : ℂ) else 0))) := by
  have : Nonempty (Fin k × Fin 4) := ⟨(⟨0, hk⟩, 0)⟩
  have : Nonempty (exampleT1Part k).parts :=
    ⟨⟨(exampleT1Part k).part (⟨0, hk⟩, 0), (exampleT1Part k).part_mem.2 (Finset.mem_univ _)⟩⟩
  set T₁ := (stripHypergraph k 4 σ ε).quotient (exampleT1Part k)
  by_cases hm : pairTwistMatch k (σ 1) (ε 1) (σ 2) (ε 2) 1 ∧
      pairTwistMatch k (σ 0) (ε 0) (σ 3) (ε 3) 1
  · simp only [hm.1, hm.2, ↓reduceIte]
    obtain ⟨hne01, hdeps, he0, he1⟩ := exampleT1_depClasses_of_match hk σ ε hm
    have hexp : -(k : ℤ) - (k : ℤ) * (depClasses T₁).card +
        (Fintype.card (exampleT1Part k).parts : ℤ) = 0 := by
      rw [hdeps, Finset.card_pair hne01, Fintype.card_coe, exampleT1Part_card]; omega
    have hlim := tendsto_tauZero_of_exponent_eq hM T₁ hexp
    have hwl : hypergraphWeightLimit T₁ c c' =
        (if ε 1 = ε 2 then (if ε 1 then star c' else c') else (c : ℂ)) *
          (if ε 0 = ε 3 then (if ε 0 then star c' else c') else (c : ℂ)) := by
      have hadj : ∀ e, T₁.adj e = ε e := fun e ↦ by simp [T₁]
      rw [hypergraphWeightLimit_def, hdeps, Finset.prod_pair hne01,
        pair_depClass_factor_eq T₁ c c' (entryTuple T₁ 0) 0 3 (by decide) he0,
        pair_depClass_factor_eq T₁ c c' (entryTuple T₁ 1) 1 2 (by decide) he1]
      simp only [hadj]; ring
    rwa [hwl] at hlim
  · have hzero : ∀ N : ℕ, tauZero (μ N) N k T₁ (M N) = 0 := fun N ↦
      tauZero_eq_zero_of_card_one hM T₁ (exampleT1_card_one_of_not_match hk σ ε hm) N
    rw [not_and_or] at hm
    rcases hm with h1 | h2
    · simp [h1, hzero]
    · simp [h2, hzero]

/-- Asymptotic comparison of $\tau_N^0[T_1]$ with the product of the two scalar covariances
(`tensor-hyper.tex:1026`). -/
theorem tendsto_tauZero_exampleT1_sub_prod_phiN {Ω : ℕ → Type*} [∀ N, MeasurableSpace (Ω N)]
    {μ : ∀ N, Measure (Ω N)} {k : ℕ} (hk : 1 ≤ k)
    {M : ∀ N, Ω N → (Fin (2 * k) → Fin N) → ℂ} {c : ℝ} {c' : ℂ}
    (hM : IsRandomTensorModel μ k M c c') (σ : Fin 4 → Equiv.Perm (Fin (2 * k)))
    (ε : Fin 4 → Bool) :
    Tendsto (fun N ↦
        tauZero (μ N) N k ((stripHypergraph k 4 σ ε).quotient (exampleT1Part k)) (M N) -
          phiN (μ N) N k (fun ω ↦
            (if ε 1 then (flattening (M N ω) (σ 1))ᴴ else flattening (M N ω) (σ 1)) *
              (if ε 2 then (flattening (M N ω) (σ 2))ᴴ else flattening (M N ω) (σ 2))) *
          phiN (μ N) N k (fun ω ↦
            (if ε 0 then (flattening (M N ω) (σ 0))ᴴ else flattening (M N ω) (σ 0)) *
              (if ε 3 then (flattening (M N ω) (σ 3))ᴴ else flattening (M N ω) (σ 3))))
      atTop (𝓝 0) := by
  have h1 := tendsto_tauZero_exampleT1 hk hM σ ε
  have h2 := (tendsto_phiN_flat_mul_flat hM (σ 1) (σ 2) (ε 1) (ε 2)).mul
    (tendsto_phiN_flat_mul_flat hM (σ 0) (σ 3) (ε 0) (ε 3))
  simpa [sub_self] using h1.sub h2

end TwistedCovariancesAndT1

end Papers.arxiv_2307_11439
