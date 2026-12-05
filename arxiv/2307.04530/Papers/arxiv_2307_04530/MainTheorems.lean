module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nikolay Vereshchagin, "On information
   content in certain objects", arXiv:2307.04530 (v1), https://arxiv.org/abs/2307.04530v1.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_04530.GameSimConvergence

/-!
# Main Lower-Bound Theorems and Open Problems

This module derives the four non-reducibility lower-bound theorems from Section 3 of Nikolay
Vereshchagin's *"On information content in certain objects"* (`arXiv:2307.04530v1`) as direct
corollaries of the parallel staircase simulation engine, together with the formal `Prop`
statements of the three formal open problems in Section 4.

Note on theorem numbering in `main-eng.tex`:
(lines 567–572, `H^U_n | N^U_{n+c}`) precedes  (lines 681–684,
`N^U_n | H^U_{n+c}`), so LaTeX compiles  as **Theorem 4**,  as
**Theorem 5**, and Polushkin's Theorem  (lines 789–796) as **Theorem 6**. The Lean
identifiers `theorem_5` / `theorem_5_on` and `theorem_4` / `theorem_4_all_nat` / `theorem_4_on`
preserve the source `.tex` label numbers ( and ) while noting the
compiled theorem numbers below.

## Main declarations

* `theorem_2`, `theorem_2_on`: compiled **Theorem 2** (, $N^U_n \mid N^V_{n+c}$).
* `theorem_3`, `theorem_3_all_nat`, `theorem_3_on`: compiled **Theorem 3** (,
  $H^U_n \mid H^V_{n+c}$).
* `theorem_5`, `theorem_5_on`: compiled **Theorem 4** (, $H^U_n \mid N^U_{n+c}$).
* `theorem_4`, `theorem_4_all_nat`, `theorem_4_on`: compiled **Theorem 5** (,
  $N^U_n \mid H^U_{n+c}$).
* `OpenProblem2Pair`, `OpenProblem1`, `OpenProblem2`, `OpenProblem3`: Section 4 Open Problems
  1–3 formalized as explicit `Prop` definitions. (Open Problem 4 at `main-eng.tex:715`, asking to
  "Provide a complete analysis for the games of Lemmas 1 and 2", is an informal open-ended
  research prompt requesting an explicit structural/closed-form parameter characterization
  analogous to Polushkin's Theorem  rather than a formal `Prop`.)

## Source correspondence

* Section 3 (`main-eng.tex`, lines 335–339, , compiled Theorem 2): `theorem_2`,
  `theorem_2_on`.
* Section 3 (`main-eng.tex`, lines 538–544, , compiled Theorem 3): `theorem_3`,
  `theorem_3_all_nat`, `theorem_3_on`.
* Section 3 (`main-eng.tex`, lines 567–572, , compiled Theorem 4): `theorem_5`,
  `theorem_5_on`.
* Section 3 (`main-eng.tex`, lines 681–684, , compiled Theorem 5): `theorem_4`,
  `theorem_4_all_nat`, `theorem_4_on`.
* Section 4 (`main-eng.tex`, lines 697–713): `OpenProblem1`, `OpenProblem2`, `OpenProblem3`
  (Open Problem 4 at line 715 is an informal research prompt).
-/

public section

namespace Papers.arxiv_2307_04530
open Computability PaperLib.Computability

private lemma exists_base_optimal_code :
    ∃ cW : Nat.Partrec.Code, IsOptimalPlainMachine (evalPlainCode cW) := by
  obtain ⟨cW, hcW⟩ := exists_evalPlainCode_eq isPlainMachine_univPlainMachine
  exact ⟨cW, hcW ▸ isOptimalPlainMachine_univPlainMachine⟩

private lemma infinite_nAt_of_offset (reg : SimRegime) (c : ℕ)
    (hc : ∀ N : ℕ, ∃ k ≥ N, reg.cAt k = c)
    (P : ℕ → ℕ → Prop) (hP : ∀ k, reg.cAt k = c → P (reg.nAt k) (reg.nAt k + c)) :
    {n : ℕ | P n (n + c)}.Infinite := by
  refine Set.infinite_of_forall_exists_gt fun a ↦ ?_
  obtain ⟨k, hk_ge, hk_c⟩ := hc (a + 1)
  have hle : k ≤ reg.nAt k := by
    rw [SimRegime.nAt_def]
    exact (sparseFirst_strictMono reg.d reg.mod3).id_le k
  refine ⟨reg.nAt k, hP k hk_c, by omega⟩

private lemma bound_five_of_sOf_nn_hh {reg : SimRegime}
    (hreg : reg = .nn ∨ reg = .hh) {k : ℕ} {ct : ℕ∞}
    (hbd : (reg.sOf (reg.nAt k) : ℕ∞) ≤ ct) :
    (reg.nAt k : ℕ∞) ≤ 3 * ct + 5 := by
  have hge := reg.nAt_ge k
  have hmod := reg.nAt_mod3 k
  have hdiv : reg.nAt k = 3 * reg.sOf (reg.nAt k) + 5 := by
    rcases hreg with rfl | rfl <;>
      simp only [SimRegime.sOf_def, SimRegime.mod3_def] at hge hmod ⊢ <;> omega
  rw [hdiv]
  push_cast
  gcongr

private lemma bound_seven_of_sOf_hn_nh {reg : SimRegime}
    (hreg : reg = .hn ∨ reg = .nh) {k : ℕ} {ct : ℕ∞}
    (hbd : (reg.sOf (reg.nAt k) : ℕ∞) ≤ ct) :
    (reg.nAt k : ℕ∞) ≤ 3 * ct + 7 := by
  have hge := reg.nAt_ge k
  have hmod := reg.nAt_mod3 k
  have hdiv : reg.nAt k = 3 * reg.sOf (reg.nAt k) + 7 := by
    rcases hreg with rfl | rfl <;>
      simp only [SimRegime.sOf_def, SimRegime.mod3_def] at hge hmod ⊢ <;> omega
  rw [hdiv]
  push_cast
  gcongr

/-! ## Section 3: Non-Reducibility Theorems (, ,
[Theorem 4],  [Theorem 5]) -/

/-- **Theorem 2** (, `main-eng.tex` lines 335–339), arbitrary total-optimal reference
machine `T`: there exist optimal plain programming languages `U, V` such that for every natural
number `c`, infinitely many `n` satisfy `totalComplexityCondOn T (encN U n) (encN V (n + c)) ≥
(n - 5) / 3` (expressed without floor truncation as `(n : ℕ∞) ≤ 3 * CT_T(...) + 5`). -/
theorem theorem_2_on {T : List Bool → List Bool →. List Bool} (hT : IsTotalOptimalMachine T) :
    ∃ U V : List Bool → List Bool →. List Bool,
      IsOptimalPlainMachine U ∧ IsOptimalPlainMachine V ∧
        ∀ c : ℕ,
          {n : ℕ | (n : ℕ∞) ≤
            3 * totalComplexityCondOn T (encN U n) (encN V (n + c)) + 5}.Infinite := by
  obtain ⟨cW, hW⟩ := exists_base_optimal_code
  obtain ⟨cT, hcT⟩ := exists_evalPlainCode_eq hT.isPlainMachine
  refine ⟨simMachineU .nn cW cT, simMachineV .nn cW cT,
    isOptimalPlainMachine_simMachineU .nn cW cT hW,
    isOptimalPlainMachine_simMachineV .nn cW cT hW, fun c ↦ ?_⟩
  refine infinite_nAt_of_offset .nn c
    (fun N ↦ by simpa [SimRegime.cAt_def] using exists_ge_sparseOffset_eq c N)
    (fun n m ↦ (n : ℕ∞) ≤ 3 * totalComplexityCondOn T (encN _ n) (encN _ m) + 5)
    fun k hkc ↦ ?_
  have hbd := bound_five_of_sOf_nn_hh (Or.inl rfl) (simGame_avoid_red_limit .nn cW cT k)
  simpa [simTarget_def, simCond_def, SimRegime.targetIsH_def, SimRegime.condIsH_def,
    SimRegime.sameMachine_def, hkc, hcT] using hbd

/-- **Theorem 2** (, `main-eng.tex` lines 335–339): there exist optimal plain
programming languages `U, V` such that for all natural `c`, there are infinitely many `n` with
`CT(N^U_n | N^V_{n+c}) ≥ (n - 5) / 3` (expressed exact over `ℕ∞` as
`(n : ℕ∞) ≤ 3 * totalComplexityCond (encN U n) (encN V (n + c)) + 5`). -/
theorem theorem_2 :
    ∃ U V : List Bool → List Bool →. List Bool,
      IsOptimalPlainMachine U ∧ IsOptimalPlainMachine V ∧
        ∀ c : ℕ,
          {n : ℕ | (n : ℕ∞) ≤
            3 * totalComplexityCond (encN U n) (encN V (n + c)) + 5}.Infinite := by
  simpa [totalComplexityCond_def] using theorem_2_on isTotalOptimalMachine_univPlainMachine

/-- **Theorem 3** (, `main-eng.tex` lines 538–544), arbitrary total-optimal reference
machine `T` and all natural `c` (including `c = 0`): there exist optimal plain programming languages
`U, V` such that for every `c : ℕ`, infinitely many `n` satisfy `totalComplexityCondOn T (encH U n)
(encH V (n + c)) ≥ (n - 5) / 3` (exact over `ℕ∞`: `(n : ℕ∞) ≤ 3 * CT_T(...) + 5`). -/
theorem theorem_3_on {T : List Bool → List Bool →. List Bool} (hT : IsTotalOptimalMachine T) :
    ∃ U V : List Bool → List Bool →. List Bool,
      IsOptimalPlainMachine U ∧ IsOptimalPlainMachine V ∧
        ∀ c : ℕ,
          {n : ℕ | (n : ℕ∞) ≤
            3 * totalComplexityCondOn T (encH U n) (encH V (n + c)) + 5}.Infinite := by
  obtain ⟨cW, hW⟩ := exists_base_optimal_code
  obtain ⟨cT, hcT⟩ := exists_evalPlainCode_eq hT.isPlainMachine
  refine ⟨simMachineU .hh cW cT, simMachineV .hh cW cT,
    isOptimalPlainMachine_simMachineU .hh cW cT hW,
    isOptimalPlainMachine_simMachineV .hh cW cT hW, fun c ↦ ?_⟩
  refine infinite_nAt_of_offset .hh c
    (fun N ↦ by simpa [SimRegime.cAt_def] using exists_ge_sparseOffset_eq c N)
    (fun n m ↦ (n : ℕ∞) ≤ 3 * totalComplexityCondOn T (encH _ n) (encH _ m) + 5)
    fun k hkc ↦ ?_
  have hbd := bound_five_of_sOf_nn_hh (Or.inr rfl) (simGame_avoid_red_limit .hh cW cT k)
  simpa [simTarget_def, simCond_def, SimRegime.targetIsH_def, SimRegime.condIsH_def,
    SimRegime.sameMachine_def, hkc, hcT] using hbd

/-- **Theorem 3**, strengthened to all `c : ℕ` (including `c = 0`). -/
theorem theorem_3_all_nat :
    ∃ U V : List Bool → List Bool →. List Bool,
      IsOptimalPlainMachine U ∧ IsOptimalPlainMachine V ∧
        ∀ c : ℕ,
          {n : ℕ | (n : ℕ∞) ≤
            3 * totalComplexityCond (encH U n) (encH V (n + c)) + 5}.Infinite := by
  simpa [totalComplexityCond_def] using theorem_3_on isTotalOptimalMachine_univPlainMachine

/-- **Theorem 3** (, `main-eng.tex` lines 538–544): there exist optimal plain
programming languages `U, V` such that for all positive integers `c`, there are infinitely many `n`
with `CT(H^U_n | H^V_{n+c}) ≥ (n - 5) / 3` (exact over `ℕ∞`:
`(n : ℕ∞) ≤ 3 * totalComplexityCond (encH U n) (encH V (n + c)) + 5`). -/
theorem theorem_3 :
    ∃ U V : List Bool → List Bool →. List Bool,
      IsOptimalPlainMachine U ∧ IsOptimalPlainMachine V ∧
        ∀ c : ℕ, 1 ≤ c →
          {n : ℕ | (n : ℕ∞) ≤
            3 * totalComplexityCond (encH U n) (encH V (n + c)) + 5}.Infinite := by
  obtain ⟨U, V, hU, hV, h⟩ := theorem_3_all_nat
  exact ⟨U, V, hU, hV, fun c _ ↦ h c⟩

/-- Compiled **Theorem 4** (, `main-eng.tex` lines 567–572; Lean identifier matches
, which precedes  in source order), arbitrary total-optimal reference
machine `T`: there exists an optimal plain programming language `U` such that for all positive
integers `c`, infinitely many `n` satisfy `totalComplexityCondOn T (encH U n) (encN U (n + c)) ≥
(n - 7) / 3` (exact over `ℕ∞`: `(n : ℕ∞) ≤ 3 * CT_T(...) + 7`). -/
theorem theorem_5_on {T : List Bool → List Bool →. List Bool} (hT : IsTotalOptimalMachine T) :
    ∃ U : List Bool → List Bool →. List Bool,
      IsOptimalPlainMachine U ∧
        ∀ c : ℕ, 1 ≤ c →
          {n : ℕ | (n : ℕ∞) ≤
            3 * totalComplexityCondOn T (encH U n) (encN U (n + c)) + 7}.Infinite := by
  obtain ⟨cW, hW⟩ := exists_base_optimal_code
  obtain ⟨cT, hcT⟩ := exists_evalPlainCode_eq hT.isPlainMachine
  refine ⟨simMachineU .hn cW cT, isOptimalPlainMachine_simMachineU .hn cW cT hW, fun c hc ↦ ?_⟩
  refine infinite_nAt_of_offset .hn c
    (fun N ↦ by
      obtain ⟨k, hk_ge, hk_eq⟩ := exists_ge_sparseOffset_eq (c - 1) N
      refine ⟨k, hk_ge, ?_⟩
      simp only [SimRegime.cAt_def, hk_eq]
      omega)
    (fun n m ↦ (n : ℕ∞) ≤ 3 * totalComplexityCondOn T (encH _ n) (encN _ m) + 7)
    fun k hkc ↦ ?_
  have hbd := bound_seven_of_sOf_hn_nh (Or.inl rfl) (simGame_avoid_red_limit .hn cW cT k)
  simpa [simTarget_def, simCond_def, SimRegime.targetIsH_def, SimRegime.condIsH_def,
    SimRegime.sameMachine_def, hkc, hcT] using hbd

/-- Compiled **Theorem 4** (, `main-eng.tex` lines 567–572; Lean identifier matches
, which precedes  in source order): there exists an optimal plain
programming language `U` such that for all positive integers `c`, there are infinitely many `n`
with `CT(H^U_n | N^U_{n+c}) ≥ (n - 7) / 3` (exact over `ℕ∞`:
`(n : ℕ∞) ≤ 3 * totalComplexityCond (encH U n) (encN U (n + c)) + 7`). -/
theorem theorem_5 :
    ∃ U : List Bool → List Bool →. List Bool,
      IsOptimalPlainMachine U ∧
        ∀ c : ℕ, 1 ≤ c →
          {n : ℕ | (n : ℕ∞) ≤
            3 * totalComplexityCond (encH U n) (encN U (n + c)) + 7}.Infinite := by
  simpa [totalComplexityCond_def] using theorem_5_on isTotalOptimalMachine_univPlainMachine

/-- Compiled **Theorem 5** (, `main-eng.tex` lines 681–684; Lean identifier matches
, which follows  in source order), arbitrary total-optimal reference
machine `T` and all natural `c` (including the diagonal case `c = 0`): there exists an optimal
plain programming language `U` such that for every `c : ℕ`, infinitely many `n` satisfy
`totalComplexityCondOn T (encN U n) (encH U (n + c)) ≥ (n - 7) / 3` (exact over `ℕ∞`:
`(n : ℕ∞) ≤ 3 * CT_T(...) + 7`). -/
theorem theorem_4_on {T : List Bool → List Bool →. List Bool} (hT : IsTotalOptimalMachine T) :
    ∃ U : List Bool → List Bool →. List Bool,
      IsOptimalPlainMachine U ∧
        ∀ c : ℕ,
          {n : ℕ | (n : ℕ∞) ≤
            3 * totalComplexityCondOn T (encN U n) (encH U (n + c)) + 7}.Infinite := by
  obtain ⟨cW, hW⟩ := exists_base_optimal_code
  obtain ⟨cT, hcT⟩ := exists_evalPlainCode_eq hT.isPlainMachine
  refine ⟨simMachineU .nh cW cT, isOptimalPlainMachine_simMachineU .nh cW cT hW, fun c ↦ ?_⟩
  refine infinite_nAt_of_offset .nh c
    (fun N ↦ by simpa [SimRegime.cAt_def] using exists_ge_sparseOffset_eq c N)
    (fun n m ↦ (n : ℕ∞) ≤ 3 * totalComplexityCondOn T (encN _ n) (encH _ m) + 7)
    fun k hkc ↦ ?_
  have hbd := bound_seven_of_sOf_hn_nh (Or.inr rfl) (simGame_avoid_red_limit .nh cW cT k)
  simpa [simTarget_def, simCond_def, SimRegime.targetIsH_def, SimRegime.condIsH_def,
    SimRegime.sameMachine_def, hkc, hcT] using hbd

/-- Compiled **Theorem 5**, strengthened to all `c : ℕ` (including `c = 0`). -/
theorem theorem_4_all_nat :
    ∃ U : List Bool → List Bool →. List Bool,
      IsOptimalPlainMachine U ∧
        ∀ c : ℕ,
          {n : ℕ | (n : ℕ∞) ≤
            3 * totalComplexityCond (encN U n) (encH U (n + c)) + 7}.Infinite := by
  simpa [totalComplexityCond_def] using theorem_4_on isTotalOptimalMachine_univPlainMachine

/-- Compiled **Theorem 5** (, `main-eng.tex` lines 681–684; Lean identifier matches
, which follows  in source order): there exists an optimal plain
programming language `U` such that for all positive integers `c`, there are infinitely many `n`
with `CT(N^U_n | H^U_{n+c}) ≥ (n - 7) / 3` (exact over `ℕ∞`:
`(n : ℕ∞) ≤ 3 * totalComplexityCond (encN U n) (encH U (n + c)) + 7`). -/
theorem theorem_4 :
    ∃ U : List Bool → List Bool →. List Bool,
      IsOptimalPlainMachine U ∧
        ∀ c : ℕ, 1 ≤ c →
          {n : ℕ | (n : ℕ∞) ≤
            3 * totalComplexityCond (encN U n) (encH U (n + c)) + 7}.Infinite := by
  obtain ⟨U, hU, h⟩ := theorem_4_all_nat
  exact ⟨U, hU, fun c _ ↦ h c⟩

/-! ## Section 4: Open Problems -/

/-- Classification of the pairs `(X, Y)` appearing in Section 4 Open Problems 2 and 3
(`main-eng.tex`, lines 702–709). -/
def OpenProblem2Pair (X Y : InfoObject) : Prop :=
  (Y = .Ltilde ∧ X ∈ ([.B, .N, .L, .G, .H, .T] : List InfoObject)) ∨
  (Y = .L ∧ X ∈ ([.B, .Ltilde, .G, .Ntilde, .T] : List InfoObject)) ∨
  (Y = .G ∧ X ∈ ([.B, .Ltilde, .L, .Ntilde, .N, .T] : List InfoObject)) ∨
  (X ≠ Y ∧ Y ∈ ([.Ntilde, .N, .H, .T] : List InfoObject))

theorem openProblem2Pair_def (X Y : InfoObject) :
    OpenProblem2Pair X Y =
      ((Y = .Ltilde ∧ X ∈ ([.B, .N, .L, .G, .H, .T] : List InfoObject)) ∨
      (Y = .L ∧ X ∈ ([.B, .Ltilde, .G, .Ntilde, .T] : List InfoObject)) ∨
      (Y = .G ∧ X ∈ ([.B, .Ltilde, .L, .Ntilde, .N, .T] : List InfoObject)) ∨
      (X ≠ Y ∧ Y ∈ ([.Ntilde, .N, .H, .T] : List InfoObject))) := by rfl

/-- **Open Problem 1** (`main-eng.tex`, lines 699–700): for each `X ∈ {.Ltilde, .L, .G, .Ntilde,
.T}`, there exist optimal plain Kleene codes `cU, cV` such that `CT(X^{cU}_n | X^{cV}_{n+c}) > d`
for all `c, d` and infinitely many `n`. -/
def OpenProblem1 : Prop :=
  ∀ X ∈ ([.Ltilde, .L, .G, .Ntilde, .T] : List InfoObject),
    ∃ cU cV : Nat.Partrec.Code,
      IsOptimalPlainMachine (evalPlainCode cU) ∧ IsOptimalPlainMachine (evalPlainCode cV) ∧
        ∀ c d : ℕ,
          {n : ℕ | (d : ℕ∞) <
            totalComplexityCond (infoObjectEnc X cU n) (infoObjectEnc X cV (n + c))}.Infinite

theorem openProblem1_def :
    OpenProblem1 =
      (∀ X ∈ ([.Ltilde, .L, .G, .Ntilde, .T] : List InfoObject),
        ∃ cU cV : Nat.Partrec.Code,
          IsOptimalPlainMachine (evalPlainCode cU) ∧ IsOptimalPlainMachine (evalPlainCode cV) ∧
            ∀ c d : ℕ,
              {n : ℕ | (d : ℕ∞) <
                totalComplexityCond (infoObjectEnc X cU n) (infoObjectEnc X cV (n +
                  c))}.Infinite) :=
  by rfl

/-- **Open Problem 2** (`main-eng.tex`, lines 702–711): for each pair `(X, Y)` satisfying
`OpenProblem2Pair X Y`, there exists an optimal plain Kleene code `cU` such that
`CT(X^{cU}_n | Y^{cU}_{n+c}) > d` for all `c, d` and infinitely many `n`. -/
def OpenProblem2 : Prop :=
  ∀ X Y : InfoObject, OpenProblem2Pair X Y →
    ∃ cU : Nat.Partrec.Code,
      IsOptimalPlainMachine (evalPlainCode cU) ∧
        ∀ c d : ℕ,
          {n : ℕ | (d : ℕ∞) <
            totalComplexityCond (infoObjectEnc X cU n) (infoObjectEnc Y cU (n + c))}.Infinite

theorem openProblem2_def :
    OpenProblem2 =
      (∀ X Y : InfoObject, OpenProblem2Pair X Y →
        ∃ cU : Nat.Partrec.Code,
          IsOptimalPlainMachine (evalPlainCode cU) ∧
            ∀ c d : ℕ,
              {n : ℕ | (d : ℕ∞) <
                totalComplexityCond (infoObjectEnc X cU n) (infoObjectEnc Y cU (n +
                  c))}.Infinite) :=
  by rfl

/-- **Open Problem 3** (`main-eng.tex`, line 713): the non-reducibility property of
`OpenProblem2` holds for *every* optimal plain Kleene code `cU`. -/
def OpenProblem3 : Prop :=
  ∀ X Y : InfoObject, OpenProblem2Pair X Y →
    ∀ cU : Nat.Partrec.Code,
      IsOptimalPlainMachine (evalPlainCode cU) →
        ∀ c d : ℕ,
          {n : ℕ | (d : ℕ∞) <
            totalComplexityCond (infoObjectEnc X cU n) (infoObjectEnc Y cU (n + c))}.Infinite

theorem openProblem3_def :
    OpenProblem3 =
      (∀ X Y : InfoObject, OpenProblem2Pair X Y →
        ∀ cU : Nat.Partrec.Code,
          IsOptimalPlainMachine (evalPlainCode cU) →
            ∀ c d : ℕ,
              {n : ℕ | (d : ℕ∞) <
                totalComplexityCond (infoObjectEnc X cU n) (infoObjectEnc Y cU (n +
                  c))}.Infinite) :=
  by rfl

-- Note on Open Problem 4 (`main-eng.tex`, line 715): "Provide a complete analysis for the games
-- of Lemmas 1 and 2" is an informal open-ended research prompt asking for an explicit
-- structural/closed-form characterization of the winning parameter sets analogous to Polushkin's
-- Theorem (, compiled Theorem 6), rather than a formal mathematical `Prop`.
-- Finite-horizon decidability of `BobWinsRedGame` / `BobWinsDiagRedGame` is provably true by
-- bounded minimax search on `[0, mh+kh] × [0, mv+kv]` / `[0, mh+kh+kd] × [0, mv+kd]`, so it is
-- omitted rather than misstating Open Problem 4 as a decidability conjecture.

end Papers.arxiv_2307_04530
