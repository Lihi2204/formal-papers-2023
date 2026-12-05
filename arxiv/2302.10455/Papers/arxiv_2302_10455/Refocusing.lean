module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Olivier Danvy, "A Deforestation of Reducts:
   Refocusing", arXiv:2302.10455, https://arxiv.org/abs/2302.10455. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2302_10455.ContinuationSOS
public import Papers.arxiv_2302_10455.ContextSOS

/-!
# The Simple Proof of Refocusing and Normalization Equivalences

This module formalizes Section 8 (`sec:the-simple-proof`) and resolves the Section 5.4 refocusing
claims (`WANTED` and `ITERATE_KK_RB_AND_ITERATE_KK_RF_ARE_EQUIVALENT`) of Olivier Danvy,
*"A Deforestation of Reducts: Refocusing"* (`arXiv:2302.10455`,
`main.tex`), together with the concrete reduction examples from
Sections 1.2 and 10.1 (`main.tex:216-231, 1908-2035`).

## Main definitions

* `Papers.arxiv_2302_10455.ValueOrDecompositionCK.toCC`: structural refunctionalization map
  lifting continuation-context decompositions to two-continuation decompositions.
* `Papers.arxiv_2302_10455.example1Term`, `example2Term`: the two arithmetic expressions from
  Section 1.2 (`(1 + 10) + (2 + 20)` and `(1 - (5 + 5)) - (2 - 20)`).

## Main results

* `Papers.arxiv_2302_10455.refocusing_aux`: the Eureka lemma (`REFOCUSING_AUX`, `main.tex:1621`)
  proved by structural induction on the outside-in context.
* `Papers.arxiv_2302_10455.refocusing`: the refocusing theorem (`REFOCUSING`, `main.tex:1589,
  1643`).
* `Papers.arxiv_2302_10455.iterateCKRB_eq_iterateCKRF`, `normalizeCKRB_eq_normalizeCKRF`,
  `normalizeD_eq_normalizeCKRF`: equivalence of reduction-based, reduction-free, and direct-style
  normalization (`main.tex:1567, 1645-1647`).
* `Papers.arxiv_2302_10455.refocusing_cc`, `iterateCCRB_eq_iterateCCRF`,
  `normalizeCCRB_eq_normalizeCCRF`, `normalizeD_eq_normalizeCCRF`: higher-order refocusing and
  normalization equivalence for the Section 5 two-continuation semantics (`WANTED`,
  `ITERATE_KK_RB_AND_ITERATE_KK_RF_ARE_EQUIVALENT`, `main.tex:1254-1258`).
* `Papers.arxiv_2302_10455.refocusing_aux_nonvacuity`: concrete intended-domain witness
  inhabiting every hypothesis of `refocusing_aux` with non-empty outside-in and inside-out
  contexts on `example2Term`.
-/

public section

namespace Papers.arxiv_2302_10455

/-! ### Section 8: The Simple Proof -/

/-- General refocusing lemma stated directly in terms of `Corr`, proved by structural induction
on the outside-in context `C_oi`. -/
theorem refocusing_corr (k_rf : Value → ValueOrDecompositionCK) (C_oi C_io : Context)
    (h_rf : Corr k_rf (C_oi.reverse ++ C_io))
    (k_rb : Value → ValueOrDecompositionCK) (h_rb : Corr k_rb C_io)
    (t' : Term) :
    decomposeTermCK (recomposeOI C_oi t') k_rb C_io =
      decomposeTermCK t' k_rf (C_oi.reverse ++ C_io) := by
  induction C_oi generalizing C_io k_rb with
  | nil =>
    simp only [recomposeOI_nil, List.reverse_nil, List.nil_append] at h_rf ⊢
    rw [h_rb.unique h_rf]
  | cons cf C_oi ih =>
    cases cf with
    | oprLeft op t₂ =>
      have h_rf' : Corr k_rf (C_oi.reverse ++ (.oprLeft op t₂ :: C_io)) := by
        simpa only [List.reverse_cons, List.append_assoc, List.singleton_append] using h_rf
      have hstep := ih (.oprLeft op t₂ :: C_io) h_rf' _ (.oprLeft op t₂ h_rb)
      simpa only [recomposeOI_oprLeft, decomposeTermCK_opr, List.reverse_cons, List.append_assoc,
        List.singleton_append] using hstep
    | oprRight v₁ op =>
      have h_rf' : Corr k_rf (C_oi.reverse ++ (.oprRight v₁ op :: C_io)) := by
        simpa only [List.reverse_cons, List.append_assoc, List.singleton_append] using h_rf
      have hstep := ih (.oprRight v₁ op :: C_io) h_rf' _ (.oprRight v₁ op h_rb)
      cases v₁ with
      | val n₁ =>
        simpa only [recomposeOI_oprRight, termOfValue_val, decomposeTermCK_opr,
          decomposeTermCK_lit, List.reverse_cons, List.append_assoc,
          List.singleton_append] using hstep

/-- The Eureka lemma of Section 8 (`REFOCUSING_AUX`, `main.tex:1621-1636`):
if `t` decomposes into `(pr, k_rf, C_oi.reverse ++ C_io)` and `Corr k_rb C_io`, then decomposing
`recomposeOI C_oi t'` with `(k_rb, C_io)` equals decomposing `t'` with
`(k_rf, C_oi.reverse ++ C_io)`. -/
theorem refocusing_aux (t : Term) (pr : PotentialRedex)
    (k_rf : Value → ValueOrDecompositionCK) (C_oi C_io : Context)
    (h_dec : decomposeCK t = .decomp pr k_rf (C_oi.reverse ++ C_io))
    (k_rb : Value → ValueOrDecompositionCK) (h_corr : Corr k_rb C_io)
    (t' : Term) :
    decomposeTermCK (recomposeOI C_oi t') k_rb C_io =
      decomposeTermCK t' k_rf (C_oi.reverse ++ C_io) :=
  refocusing_corr k_rf C_oi C_io (decomposeCK_yields_corr h_dec) k_rb h_corr t'

/-- The refocusing theorem (`REFOCUSING` / `REFOCUSING_WITH_A_STRIPPED_PROOF`,
`main.tex:1589, 1643`): recomposing an inside-out context obtained from `decomposeCK t` around
any term `t'` and decomposing from the root gives the same result as continuing `decomposeTermCK`
on `t'` with the saved continuation and context. -/
theorem refocusing (t : Term) (pr : PotentialRedex)
    (k_rf : Value → ValueOrDecompositionCK) (C_io : Context)
    (h_dec : decomposeCK t = .decomp pr k_rf C_io) (t' : Term) :
    decomposeCK (recomposeIO C_io t') = decomposeTermCK t' k_rf C_io := by
  rw [recomposeIO_eq_recomposeOI_reverse, decomposeCK_eq]
  have h_dec' : decomposeCK t = .decomp pr k_rf (C_io.reverse.reverse ++ []) := by
    simpa only [List.reverse_reverse, List.append_nil] using h_dec
  have h := refocusing_aux t pr k_rf C_io.reverse [] h_dec' .value .nil t'
  simpa only [List.reverse_reverse, List.append_nil] using h

/-- Reduction-based and reduction-free iteration coincide on any `Corr`-coherent decomposition. -/
theorem iterateCKRB_eq_iterateCKRF_of_corr (fuel : Nat) (vd : ValueOrDecompositionCK)
    (hcorr : ∀ pr kd ctx, vd = .decomp pr kd ctx → Corr kd ctx) :
    iterateCKRB fuel vd = iterateCKRF fuel vd := by
  induction fuel generalizing vd with
  | zero => simp only [iterateCKRB_zero, iterateCKRF_zero]
  | succ fuel ih =>
    cases vd with
    | value v => simp only [iterateCKRB_succ_value, iterateCKRF_succ_value]
    | decomp pr kd ctx =>
      simp only [iterateCKRB_succ_decomp, iterateCKRF_succ_decomp]
      cases contract pr with
      | error s => rfl
      | contractum t' =>
        have hkd : Corr kd ctx := hcorr pr kd ctx rfl
        have hkd' : Corr kd (ctx.reverse.reverse ++ []) := by
          simpa only [List.reverse_reverse, List.append_nil] using hkd
        have href : decomposeCK (recomposeIO ctx t') = decomposeTermCK t' kd ctx := by
          rw [recomposeIO_eq_recomposeOI_reverse, decomposeCK_eq]
          simpa only [List.reverse_reverse, List.append_nil] using
            refocusing_corr kd ctx.reverse [] hkd' .value .nil t'
        dsimp only
        rw [← href]
        exact ih (decomposeCK (recomposeIO ctx t'))
          (fun _ _ _ h ↦ decomposeCK_yields_corr h)

/-- Equivalence of reduction-based and reduction-free iteration on decomposed terms
(`ITERATE_KC_RB_AND_ITERATE_KC_RF_ARE_EQUIVALENT`, `main.tex:1567, 1645-1646`). -/
theorem iterateCKRB_eq_iterateCKRF (fuel : Nat) (t : Term) :
    iterateCKRB fuel (decomposeCK t) = iterateCKRF fuel (decomposeCK t) :=
  iterateCKRB_eq_iterateCKRF_of_corr fuel (decomposeCK t)
    (fun _ _ _ h ↦ decomposeCK_yields_corr h)

/-- Equivalence of reduction-based and reduction-free normalization (`main.tex:1646-1647`). -/
theorem normalizeCKRB_eq_normalizeCKRF (fuel : Nat) (t : Term) :
    normalizeCKRB fuel t = normalizeCKRF fuel t := by
  rw [normalizeCKRB_eq, normalizeCKRF_eq]
  exact iterateCKRB_eq_iterateCKRF fuel t

/-- End-to-end equivalence of direct-style SOS normalization `normalizeD` and reduction-free
normalization `normalizeCKRF`. -/
theorem normalizeD_eq_normalizeCKRF (fuel : Nat) (t : Term) :
    normalizeD fuel t = normalizeCKRF fuel t :=
  (normalizeD_eq_normalizeCKRB fuel t).trans (normalizeCKRB_eq_normalizeCKRF fuel t)

/-! ### Section 5.4: Transporting Refocusing to Two-Continuation Semantics (`WANTED`) -/

/-- Lift a continuation-context decomposition to a two-continuation decomposition by replacing
each inside-out context `ctx` with its recomposing continuation `recomposeIO ctx`. -/
def ValueOrDecompositionCK.toCC : ValueOrDecompositionCK → ValueOrDecompositionCC
  | .value v => .value v
  | .decomp pr kd ctx => .decomp pr (fun v ↦ (kd v).toCC) (recomposeIO ctx)

@[simp]
theorem ValueOrDecompositionCK.toCC_value (v : Value) :
    (ValueOrDecompositionCK.value v).toCC = .value v := by rfl

@[simp]
theorem ValueOrDecompositionCK.toCC_decomp (pr : PotentialRedex)
    (kd : Value → ValueOrDecompositionCK) (ctx : Context) :
    (ValueOrDecompositionCK.decomp pr kd ctx).toCC =
      .decomp pr (fun v ↦ (kd v).toCC) (recomposeIO ctx) := by rfl

/-- Refunctionalizing `decomposeTermCK` reproduces `decomposeTermCC`. -/
theorem decomposeTermCK_toCC (t : Term) (kd : Value → ValueOrDecompositionCK) (ctx : Context) :
    (decomposeTermCK t kd ctx).toCC =
      decomposeTermCC t (fun v ↦ (kd v).toCC) (recomposeIO ctx) := by
  induction t generalizing kd ctx with
  | lit n =>
    simp only [decomposeTermCK_lit, decomposeTermCC_lit]
  | opr t₁ op t₂ ih₁ ih₂ =>
    rw [decomposeTermCK_opr, decomposeTermCC_opr, ih₁]
    have hkd :
        (fun v₁ ↦
          (decomposeTermCK t₂
            (fun v₂ ↦ .decomp (.opr v₁ op v₂) kd ctx)
            (.oprRight v₁ op :: ctx)).toCC) =
        (fun v₁ ↦
          decomposeTermCC t₂
            (fun v₂ ↦ .decomp (.opr v₁ op v₂) (fun v ↦ (kd v).toCC) (recomposeIO ctx))
            (fun t₂' ↦ recomposeIO ctx (.opr (termOfValue v₁) op t₂'))) := by
      funext v₁
      rw [ih₂]
      have hkr₂ : recomposeIO (.oprRight v₁ op :: ctx) =
          fun t₂' ↦ recomposeIO ctx (.opr (termOfValue v₁) op t₂') := by
        funext t₂'
        exact recomposeIO_oprRight v₁ op ctx t₂'
      rw [hkr₂]
      rfl
    have hkr₁ : recomposeIO (.oprLeft op t₂ :: ctx) =
        fun t₁' ↦ recomposeIO ctx (.opr t₁' op t₂) := by
      funext t₁'
      exact recomposeIO_oprLeft op t₂ ctx t₁'
    rw [hkd, hkr₁]

/-- Top-level refunctionalization relates `decomposeCK` and `decomposeCC`. -/
theorem decomposeCK_toCC (t : Term) : (decomposeCK t).toCC = decomposeCC t := by
  rw [decomposeCK_eq, decomposeCC_eq, decomposeTermCK_toCC]
  have hid : recomposeIO [] = id := by
    funext t'
    exact recomposeIO_nil t'
  rw [hid]
  rfl

/-- The higher-order refocusing theorem requested in Section 5.4 (`WANTED`, `main.tex:1258`),
proved by transporting Section 8's `refocusing` theorem back through `toCC`. -/
theorem refocusing_cc (t : Term) (pr : PotentialRedex)
    (kd : Value → ValueOrDecompositionCC) (kr : Term → Term)
    (h_dec : decomposeCC t = .decomp pr kd kr) (t' : Term) :
    decomposeCC (kr t') = decomposeTermCC t' kd kr := by
  have hcc : (decomposeCK t).toCC = .decomp pr kd kr := by
    rw [decomposeCK_toCC, h_dec]
  cases hck : decomposeCK t with
  | value v =>
    rw [hck, ValueOrDecompositionCK.toCC_value] at hcc
    cases hcc
  | decomp pr' kd_ck ctx =>
    rw [hck, ValueOrDecompositionCK.toCC_decomp] at hcc
    cases hcc
    have href := refocusing t pr kd_ck ctx hck t'
    calc
      decomposeCC (recomposeIO ctx t')
          = (decomposeCK (recomposeIO ctx t')).toCC := (decomposeCK_toCC _).symm
      _ = (decomposeTermCK t' kd_ck ctx).toCC := by rw [href]
      _ = decomposeTermCC t' (fun v ↦ (kd_ck v).toCC) (recomposeIO ctx) :=
        decomposeTermCK_toCC t' kd_ck ctx

/-- Equivalence of reduction-based and reduction-free iteration in the two-continuation semantics
(`ITERATE_KK_RB_AND_ITERATE_KK_RF_ARE_EQUIVALENT`, `main.tex:1254`). -/
theorem iterateCCRB_eq_iterateCCRF (fuel : Nat) (t : Term) :
    iterateCCRB fuel (decomposeCC t) = iterateCCRF fuel (decomposeCC t) := by
  induction fuel generalizing t with
  | zero => simp only [iterateCCRB_zero, iterateCCRF_zero]
  | succ fuel ih =>
    cases hdec : decomposeCC t with
    | value v => simp only [iterateCCRB_succ_value, iterateCCRF_succ_value]
    | decomp pr kd kr =>
      simp only [iterateCCRB_succ_decomp, iterateCCRF_succ_decomp]
      cases contract pr with
      | error s => rfl
      | contractum t' =>
        dsimp only
        rw [← refocusing_cc t pr kd kr hdec t']
        exact ih (kr t')

/-- Equivalence of reduction-based and reduction-free normalization with two continuations
(`main.tex:1251-1255`). -/
theorem normalizeCCRB_eq_normalizeCCRF (fuel : Nat) (t : Term) :
    normalizeCCRB fuel t = normalizeCCRF fuel t := by
  rw [normalizeCCRB_eq, normalizeCCRF_eq]
  exact iterateCCRB_eq_iterateCCRF fuel t

/-- End-to-end equivalence of `normalizeD` and two-continuation reduction-free `normalizeCCRF`. -/
theorem normalizeD_eq_normalizeCCRF (fuel : Nat) (t : Term) :
    normalizeD fuel t = normalizeCCRF fuel t :=
  (normalizeD_eq_normalizeCCRB fuel t).trans (normalizeCCRB_eq_normalizeCCRF fuel t)

/-! ### Concrete Examples (Sections 1.2 & 10.1) and Non-Vacuity Witnesses -/

/-- First example term from Section 1.2 (`main.tex:217`): `(1 + 10) + (2 + 20)`. -/
def example1Term : Term :=
  .opr (.opr (.lit 1) .add (.lit 10)) .add (.opr (.lit 2) .add (.lit 20))

/-- Second example term from Sections 1.2 & 10.1 (`main.tex:226, 1920`):
`(1 - (5 + 5)) - (2 - 20)`. -/
def example2Term : Term :=
  .opr (.opr (.lit 1) .sub (.opr (.lit 5) .add (.lit 5))) .sub (.opr (.lit 2) .sub (.lit 20))

/-- First reduction sequence of Section 1.2 (`main.tex:217-223`):
`(1 + 10) + (2 + 20) ⟶ 11 + (2 + 20) ⟶ 11 + 22 ⟶ 33`. -/
theorem example1_reduction_sequence :
    reduceD example1Term = .term (.opr (.lit 11) .add (.opr (.lit 2) .add (.lit 20))) ∧
    reduceD (.opr (.lit 11) .add (.opr (.lit 2) .add (.lit 20))) =
      .term (.opr (.lit 11) .add (.lit 22)) ∧
    reduceD (.opr (.lit 11) .add (.lit 22)) = .term (.lit 33) ∧
    normalizeD 4 example1Term = some (.value (.val 33)) ∧
    normalizeCKRF 4 example1Term = some (.value (.val 33)) := by
  have h₁ : reduceD example1Term =
      .term (.opr (.lit 11) .add (.opr (.lit 2) .add (.lit 20))) := by
    simp only [example1Term, reduceD_opr, reduceD_lit, contract_add]
  have h₂ : reduceD (.opr (.lit 11) .add (.opr (.lit 2) .add (.lit 20))) =
      .term (.opr (.lit 11) .add (.lit 22)) := by
    simp only [reduceD_opr, reduceD_lit, termOfValue_val, contract_add]
  have h₃ : reduceD (.opr (.lit 11) .add (.lit 22)) = .term (.lit 33) := by
    simp only [reduceD_opr, reduceD_lit, contract_add]
  have hnorm : normalizeD 4 example1Term = some (.value (.val 33)) := by
    simp only [normalizeD_succ, h₁, h₂, h₃, reduceD_lit]
  refine ⟨h₁, h₂, h₃, hnorm, ?_⟩
  rw [← normalizeD_eq_normalizeCKRF]
  exact hnorm

/-- Second reduction sequence of Section 1.2 (`main.tex:226-230`):
`(1 - (5 + 5)) - (2 - 20) ⟶ (1 - 10) - (2 - 20) ⟶ "numerical underflow: -9"`. -/
theorem example2_reduction_sequence :
    reduceD example2Term =
      .term (.opr (.opr (.lit 1) .sub (.lit 10)) .sub (.opr (.lit 2) .sub (.lit 20))) ∧
    reduceD (.opr (.opr (.lit 1) .sub (.lit 10)) .sub (.opr (.lit 2) .sub (.lit 20))) =
      .stuck "numerical underflow: -9" ∧
    normalizeD 5 example2Term = some (.error "numerical underflow: -9") ∧
    normalizeCKRF 5 example2Term = some (.error "numerical underflow: -9") := by
  have h₁ : reduceD example2Term =
      .term (.opr (.opr (.lit 1) .sub (.lit 10)) .sub (.opr (.lit 2) .sub (.lit 20))) := by
    simp only [example2Term, reduceD_opr, reduceD_lit, termOfValue_val, contract_add]
  have hsub : contract (.opr (.val 1) .sub (.val 10)) = .error "numerical underflow: -9" := by
    rw [contract_sub_of_lt (show (1 : Nat) < 10 by omega)]
    exact congrArg ContractumOrError.error underflowMessage_nine
  have h₂ : reduceD (.opr (.opr (.lit 1) .sub (.lit 10)) .sub (.opr (.lit 2) .sub (.lit 20))) =
      .stuck "numerical underflow: -9" := by
    simp only [reduceD_opr, reduceD_lit, hsub]
  have hnorm : normalizeD 5 example2Term = some (.error "numerical underflow: -9") := by
    simp only [normalizeD_succ, h₁, h₂]
  refine ⟨h₁, h₂, hnorm, ?_⟩
  rw [← normalizeD_eq_normalizeCKRF]
  exact hnorm

/-- Joint non-vacuity witness for `refocusing_aux`, `refocusing`, and `Corr` on `example2Term`
(`main.tex:1998-2026`), with strictly non-empty outside-in and inside-out contexts covering both
`oprLeft` and `oprRight` control frames. -/
theorem refocusing_aux_nonvacuity :
    ∃ (pr : PotentialRedex) (k_rf k_rb : Value → ValueOrDecompositionCK)
      (C_oi C_io : Context),
      C_oi ≠ [] ∧
      C_io ≠ [] ∧
      decomposeCK example2Term = .decomp pr k_rf (C_oi.reverse ++ C_io) ∧
      Corr k_rb C_io ∧
      recomposeIO (C_oi.reverse ++ C_io) (termOfPotentialRedex pr) = example2Term := by
  let C_oi : Context := [.oprRight (.val 1) .sub]
  let C_io : Context := [.oprLeft .sub (.opr (.lit 2) .sub (.lit 20))]
  let k_rb : Value → ValueOrDecompositionCK :=
    fun v₁ ↦
      decomposeTermCK (.opr (.lit 2) .sub (.lit 20))
        (fun v₂ ↦ .decomp (.opr v₁ .sub v₂) .value [])
        (.oprRight v₁ .sub :: [])
  let k_rf : Value → ValueOrDecompositionCK :=
    fun v₂ ↦ .decomp (.opr (.val 1) .sub v₂) k_rb C_io
  have hdec : decomposeCK example2Term =
      .decomp (.opr (.val 5) .add (.val 5)) k_rf (C_oi.reverse ++ C_io) := by
    simp only [example2Term, decomposeCK_eq, decomposeTermCK_opr, decomposeTermCK_lit, C_oi, C_io,
      List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append, k_rf, k_rb]
  have hcorr : Corr k_rb C_io :=
    .oprLeft .sub (.opr (.lit 2) .sub (.lit 20)) .nil
  exact ⟨.opr (.val 5) .add (.val 5), k_rf, k_rb, C_oi, C_io,
    by decide, by decide, hdec, hcorr, thereAndBackCK_decomp hdec⟩

end Papers.arxiv_2302_10455
