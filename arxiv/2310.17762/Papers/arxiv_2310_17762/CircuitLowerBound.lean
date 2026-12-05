module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zeyong Li, "Symmetric Exponential Time
   Requires Near-Maximum Circuit Size: Simplified, Truly Uniform", arXiv:2310.17762,
   https://arxiv.org/abs/2310.17762. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2310_17762/README.md.
-/

public import Papers.arxiv_2310_17762.TruthTableGenerator
import CslibFrontier.Computability.Complexity.Classes.Oracle.Closure
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div
import CslibFrontier.Tactic.EncLen

/-!
# Near-Maximum Circuit Lower Bounds for `S_2E` and `Σ_2E ∩ Π_2E`

Combines the uniform relativized truth-table generator `TTOracle` (`TruthTableGenerator.lean`)
with the single-valued `FS_2P^A` Range Avoidance algorithm (`StretchAvoid.lean`) to establish
Theorem 2 / Corollary L708 (`S_2E^A ⊄ i.o.-SIZE^A[2 ^ n / n]`) and Corollary 4
(`Σ_2E^A ∩ Π_2E^A ⊄ i.o.-SIZE^A[2 ^ n / n]`), both relativized and unrelativized, from
Zeyong Li, *Symmetric Exponential Time Requires Near-Maximum Circuit Size: Simplified, Truly
Uniform* (`arXiv:2310.17762`).

## Main definitions

* `ttOracleInst`: canonical `A`-oracle truth-table generator instance for input length `n`.
* `hardLanguageOracle`: canonical hard language in `S_2E^A` avoiding `i.o.-SIZE^A[2 ^ n / n]`.

## Main results

* `hardLanguageOracle_mem_S2EOracle`, `hardLanguageOracle_not_mem_ioSIZEOracle`: membership in
  `S_2E^A` and almost-everywhere `2 ^ n / n` circuit lower bound.
* `S2EOracle_not_subset_ioSIZEOracle`, `S2E_not_subset_ioSIZE`: **Theorem 2 / Corollary L708**
  (`S_2E^A ⊄ i.o.-SIZE^A[2 ^ n / n]` for every oracle `A`, and `S_2E ⊄ i.o.-SIZE[2 ^ n / n]`).
* `Sigma2EOracle_inter_Pi2EOracle_not_subset_ioSIZEOracle`,
  `Sigma2E_inter_Pi2E_not_subset_ioSIZE`: **Corollary 4** (`Σ_2E ∩ Π_2E ⊄ i.o.-SIZE[2 ^ n / n]`,
  relativized and unrelativized).
-/

public section

namespace Papers.arxiv_2310_17762

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Cslib.Complexity
open Turing.MultiTapeTM Filter

/-- Canonical `A`-oracle truth-table instance for input length `n`. -/
@[expose] def ttOracleInst (n : ℕ) : OracleCircuitInst :=
  ⟨(stackOracleLen n (2 ^ n / n), 2 ^ n), TTOracle n (2 ^ n / n)⟩

/-- Canonical hard language `hardLanguageOracle A` built from the single-valued `FS_2P^A`
algorithm for `Avoid^A` applied to `TTOracle n (2 ^ n / n)` for `n ≥ 2 ^ 16`. -/
noncomputable def hardLanguageOracle (A : Language Bool) : Language Bool :=
  let h := singleValuedFS2POracle_avoid A
  let hspec := h.choose_spec.choose_spec.2
  {x | 2 ^ 16 ≤ x.length ∧
    ((hspec (ttOracleInst x.length)).choose).getD (bitsToNatLE x) false = true}

/-- `hardLanguageOracle A` lies in `S_2E^A`. -/
theorem hardLanguageOracle_mem_S2EOracle (A : Language Bool) :
    (hardLanguageOracle A : Set (List Bool)) ∈ S2EOracle (A : Set (List Bool)) encBits := by
  set h := singleValuedFS2POracle_avoid A
  set ℓ := h.choose
  set V := h.choose_spec.choose
  have hV : ComputableInPolyTimeWithOracle (A : Set (List Bool)) V
      (encPair encOracleCircuitInst (encPair encBits encBits)) encBits :=
    h.choose_spec.choose_spec.1
  have hspec := h.choose_spec.choose_spec.2
  have hInstPoly := computableInPolyTime_TTOracleInst
  obtain ⟨q, hq⟩ := exists_polynomial_eval_length_le_of_pt hInstPoly ℓ
  have hInputLen : ∀ n ≥ 1,
      (encPair (encPair encUnary encUnary) encUnary ((2 ^ n, n), 2 ^ n / n)).length ≤
        7 * 2 ^ n + 3 := by
    intro n hn1
    rw [length_encPair, length_encPair]
    dsimp only
    have h1 : (encUnary (2 ^ n)).length = 2 ^ n := List.length_replicate
    have h2 : (encUnary n).length = n := List.length_replicate
    have h3 : (encUnary (2 ^ n / n)).length = 2 ^ n / n := List.length_replicate
    have hnLe : n ≤ 2 ^ n := Nat.le_of_lt Nat.lt_two_pow_self
    have hdivLe : 2 ^ n / n ≤ 2 ^ n := Nat.div_le_self _ _
    omega
  obtain ⟨C, D, hCD⟩ : ∃ C D : ℕ, ∀ m : ℕ, q.eval (7 * m + 3) ≤ C * (m + 1) ^ D := by
    let p' : Polynomial ℕ := q.comp (Polynomial.C 7 * Polynomial.X + Polynomial.C 3)
    refine ⟨p'.sum (fun _ c => c) + 1, p'.natDegree, fun m => ?_⟩
    have hcomp : q.eval (7 * m + 3) = p'.eval m := by
      simp [p', Polynomial.eval_comp]
    rw [hcomp, Polynomial.eval_eq_sum]
    calc ∑ i ∈ p'.support, p'.coeff i * m ^ i
        ≤ ∑ i ∈ p'.support, p'.coeff i * (m + 1) ^ p'.natDegree := by
          refine Finset.sum_le_sum fun i hi => Nat.mul_le_mul_left _ ?_
          have hdeg : i ≤ p'.natDegree := Polynomial.le_natDegree_of_mem_supp i hi
          calc m ^ i ≤ (m + 1) ^ i := Nat.pow_le_pow_left (Nat.le_succ m) i
            _ ≤ (m + 1) ^ p'.natDegree := Nat.pow_le_pow_right (Nat.succ_pos m) hdeg
      _ = (∑ i ∈ p'.support, p'.coeff i) * (m + 1) ^ p'.natDegree := by rw [Finset.sum_mul]
      _ ≤ (p'.sum (fun _ c => c) + 1) * (m + 1) ^ p'.natDegree :=
          Nat.mul_le_mul_right _ (Nat.le_succ _)
  let k : ℕ := 2 * D + C + 2
  have hkBound : ∀ n ≥ 1, ℓ.eval (encOracleCircuitInst (ttOracleInst n)).length ≤ 2 ^ (k * n) := by
    intro n hn1
    have h1 : ℓ.eval (encOracleCircuitInst (ttOracleInst n)).length ≤
        q.eval (encPair (encPair encUnary encUnary) encUnary ((2 ^ n, n), 2 ^ n / n)).length :=
      hq ((2 ^ n, n), 2 ^ n / n)
    have h2 : q.eval (encPair (encPair encUnary encUnary) encUnary ((2 ^ n, n), 2 ^ n / n)).length ≤
        q.eval (7 * 2 ^ n + 3) := poly_eval_mono q (hInputLen n hn1)
    have h3 : q.eval (7 * 2 ^ n + 3) ≤ C * (2 ^ n + 1) ^ D := hCD (2 ^ n)
    have h4 : 2 ^ n + 1 ≤ 2 ^ (2 * n) := by
      have hpos : 1 ≤ 2 ^ n := Nat.one_le_two_pow
      have hsq : 2 ^ (2 * n) = 2 ^ n * 2 ^ n := by rw [two_mul, pow_add]
      have hge2 : 2 ≤ 2 ^ n := by
        calc 2 = 2 ^ 1 := by decide
          _ ≤ 2 ^ n := Nat.pow_le_pow_right (by decide) hn1
      nlinarith
    have h5 : (2 ^ n + 1) ^ D ≤ 2 ^ (2 * D * n) := by
      calc (2 ^ n + 1) ^ D ≤ (2 ^ (2 * n)) ^ D := Nat.pow_le_pow_left h4 D
        _ = 2 ^ (2 * n * D) := (Nat.pow_mul 2 (2 * n) D).symm
        _ = 2 ^ (2 * D * n) := by ring_nf
    have h6 : C ≤ 2 ^ (C * n) := by
      have hlt : C ≤ 2 ^ C := le_of_lt Nat.lt_two_pow_self
      exact hlt.trans (Nat.pow_le_pow_right (by decide) (Nat.le_mul_of_pos_right C hn1))
    calc ℓ.eval (encOracleCircuitInst (ttOracleInst n)).length
        ≤ C * (2 ^ n + 1) ^ D := h1.trans (h2.trans h3)
      _ ≤ 2 ^ (C * n) * 2 ^ (2 * D * n) := Nat.mul_le_mul h6 h5
      _ = 2 ^ ((2 * D + C) * n) := by rw [← pow_add]; congr 1; ring
      _ ≤ 2 ^ (k * n) := Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right n (by omega))
  let encIn := encPair encBits (encPair encBits encBits)
  let mkInst : (ℕ × ℕ) × ℕ → OracleCircuitInst := fun p =>
    ⟨(stackOracleLen p.1.2 p.2, p.1.1), TTOracleAux p.1.1 p.1.2 p.2⟩
  let buildArgs : List Bool × (List Bool × List Bool) → (ℕ × ℕ) × ℕ := fun q =>
    let cap := min q.2.1.length q.2.2.length
    let N := cappedTwoPow q.1.length cap
    ((N, q.1.length), N / q.1.length)
  let buildInst : List Bool × (List Bool × List Bool) → OracleCircuitInst := mkInst ∘ buildArgs
  let V' : List Bool × (List Bool × List Bool) → Bool := fun q =>
    if 2 ^ 16 ≤ q.1.length then
      let c := buildInst q
      let reqLen := ℓ.eval (encOracleCircuitInst c).length
      let tt := V (c, (q.2.1.take reqLen, q.2.2.take reqLen))
      tt.getD (cappedBitsToNat q.1 tt.length) false
    else false
  have hV' : ComputableInPolyTimeWithOracle (A : Set (List Bool)) V' encIn encBool := by
    have hx := ComputableInPolyTime.fst encBits (encPair encBits encBits)
    have hP1 := (ComputableInPolyTime.snd encBits (encPair encBits encBits)).fst'
    have hP2 := (ComputableInPolyTime.snd encBits (encPair encBits encBits)).snd'
    have hn := ComputableInPolyTime.length_bits_comp hx
    have hcap := ComputableInPolyTime.unary_min.comp
      ((ComputableInPolyTime.length_bits_comp hP1).prod (ComputableInPolyTime.length_bits_comp hP2))
    have hN := computableInPolyTime_cappedTwoPow hn hcap
    have hs := ComputableInPolyTime.unary_div' hN hn
    have hba : ComputableInPolyTime buildArgs encIn
        (encPair (encPair encUnary encUnary) encUnary) := (hN.prod hn).prod hs
    have hc : ComputableInPolyTime buildInst encIn encOracleCircuitInst :=
      hInstPoly.comp hba
    have hreq : ComputableInPolyTime (fun q => ℓ.eval (encOracleCircuitInst (buildInst q)).length)
        encIn encUnary :=
      (ComputableInPolyTime.unary_eval ℓ).comp
        (ComputableInPolyTime.length_bits_comp hc.encoding_comp)
    have harg : ComputableInPolyTime
        (fun q : List Bool × (List Bool × List Bool) =>
          (buildInst q, (q.2.1.take (ℓ.eval (encOracleCircuitInst (buildInst q)).length),
            q.2.2.take (ℓ.eval (encOracleCircuitInst (buildInst q)).length))))
        encIn (encPair encOracleCircuitInst (encPair encBits encBits)) :=
      hc.prod ((ComputableInPolyTime.bitsTakeWithInput hP1 hreq).prod
        (ComputableInPolyTime.bitsTakeWithInput hP2 hreq))
    have htt : ComputableInPolyTimeWithOracle (A : Set (List Bool))
        (fun q => V (buildInst q,
          (q.2.1.take (ℓ.eval (encOracleCircuitInst (buildInst q)).length),
           q.2.2.take (ℓ.eval (encOracleCircuitInst (buildInst q)).length))))
        encIn encBits := hV.preprocess harg
    have hpair := (hx.computableInPolyTimeWithOracle (A : Set (List Bool))).prod htt
    have hpost : ComputableInPolyTime
        (fun p : List Bool × List Bool =>
          if 2 ^ 16 ≤ p.1.length then p.2.getD (cappedBitsToNat p.1 p.2.length) false else false)
        (encPair encBits encBits) encBool := by
      have hp1 := ComputableInPolyTime.fst encBits encBits
      have hp2 := ComputableInPolyTime.snd encBits encBits
      have hcond : ComputableInPolyTime (fun p : List Bool × List Bool =>
          !decide (p.1.length < 2 ^ 16)) (encPair encBits encBits) encBool :=
        ComputableInPolyTime.bool_not.comp
          (ComputableInPolyTime.unary_lt.comp
            ((ComputableInPolyTime.length_bits_comp hp1).prod (.const (2 ^ 16))))
      have hidx := computableInPolyTime_cappedBitsToNat hp1
        (ComputableInPolyTime.length_bits_comp hp2)
      have hbit := ComputableInPolyTime.bitsGetDWithInput hp2 hidx false
      refine (ComputableInPolyTime.ite' hcond hbit (.const false)).of_enc_eq fun p =>
        congrArg encBool ?_
      by_cases h16 : 2 ^ 16 ≤ p.1.length
      · have hnot : ¬p.1.length < 2 ^ 16 := by omega
        simp only [h16, hnot, ↓reduceIte, decide_false, Bool.not_false]
      · have hlt : p.1.length < 2 ^ 16 := by omega
        simp only [h16, hlt, ↓reduceIte, decide_true, Bool.not_true, Bool.false_eq_true]
    exact hpair.map hpost
  refine ⟨k, V', hV', fun x => ?_⟩
  have hbuildEq : ∀ (p1 p2 : List Bool), p1.length = 2 ^ (k * x.length) →
      p2.length = 2 ^ (k * x.length) → buildInst (x, (p1, p2)) = ttOracleInst x.length := by
    intro p1 p2 hp1 hp2
    have hpowLe : 2 ^ x.length ≤ 2 ^ (k * x.length) :=
      Nat.pow_le_pow_right (by decide) (Nat.le_mul_of_pos_left x.length (by omega))
    have hcapEq : cappedTwoPow x.length (min p1.length p2.length) = 2 ^ x.length := by
      rw [cappedTwoPow_eq, hp1, hp2, min_self, Nat.min_eq_left hpowLe]
    exact congrArg (fun N =>
      (⟨(stackOracleLen x.length (N / x.length), N),
        TTOracleAux N x.length (N / x.length)⟩ : OracleCircuitInst)) hcapEq
  by_cases h16 : 2 ^ 16 ≤ x.length
  · have hn1 : 1 ≤ x.length := by omega
    have hreqLe := hkBound x.length hn1
    set y := (hspec (ttOracleInst x.length)).choose
    have hySpec := (hspec (ttOracleInst x.length)).choose_spec
    obtain ⟨⟨⟨π₁, hπ₁, hall₁⟩, ⟨π₂, hπ₂, hall₂⟩⟩, hni⟩ := hySpec
    change π₁.length = ℓ.eval (encOracleCircuitInst (ttOracleInst x.length)).length at hπ₁
    change π₂.length = ℓ.eval (encOracleCircuitInst (ttOracleInst x.length)).length at hπ₂
    change ∀ q₂, q₂.length = ℓ.eval (encOracleCircuitInst (ttOracleInst x.length)).length →
      V (ttOracleInst x.length, (π₁, q₂)) = y at hall₁
    change ∀ q₁, q₁.length = ℓ.eval (encOracleCircuitInst (ttOracleInst x.length)).length →
      V (ttOracleInst x.length, (q₁, π₂)) = y at hall₂
    have hyLen : y.length = 2 ^ x.length := (hni (stackOracleLen_lt_two_pow h16)).1
    have hidxEq : cappedBitsToNat x y.length = bitsToNatLE x := by
      rw [cappedBitsToNat_eq, hyLen]
      exact Nat.min_eq_left (le_of_lt bitsToNatLE_lt)
    constructor
    · intro hxMem
      have hbitTrue : y.getD (bitsToNatLE x) false = true := hxMem.2
      refine ⟨π₁ ++ List.replicate (2 ^ (k * x.length) - π₁.length) false,
        by change (π₁ ++ List.replicate (2 ^ (k * x.length) - π₁.length) false).length =
            2 ^ (k * x.length); simp; omega, fun q₂ hq₂ => ?_⟩
      change q₂.length = 2 ^ (k * x.length) at hq₂
      have hlen1 : (π₁ ++ List.replicate (2 ^ (k * x.length) - π₁.length) false).length =
          2 ^ (k * x.length) := by simp; omega
      have hb := hbuildEq _ _ hlen1 hq₂
      have ht1 : (π₁ ++ List.replicate (2 ^ (k * x.length) - π₁.length) false).take
          (ℓ.eval (encOracleCircuitInst (ttOracleInst x.length)).length) = π₁ := by
        rw [← hπ₁]; exact List.take_left' rfl
      have ht2 : (q₂.take (ℓ.eval (encOracleCircuitInst (ttOracleInst x.length)).length)).length =
          ℓ.eval (encOracleCircuitInst (ttOracleInst x.length)).length := by
        rw [List.length_take, hq₂]; exact Nat.min_eq_left hreqLe
      simp only [V', h16, ↓reduceIte, hb, ht1, hall₁ _ ht2, hidxEq, hbitTrue]
    · intro hxNot
      have hbitFalse : y.getD (bitsToNatLE x) false = false := by
        cases hget : y.getD (bitsToNatLE x) false with
        | false => rfl
        | true => exact absurd ⟨h16, hget⟩ hxNot
      refine ⟨π₂ ++ List.replicate (2 ^ (k * x.length) - π₂.length) false,
        by change (π₂ ++ List.replicate (2 ^ (k * x.length) - π₂.length) false).length =
            2 ^ (k * x.length); simp; omega, fun q₁ hq₁ => ?_⟩
      change q₁.length = 2 ^ (k * x.length) at hq₁
      have hlen2 : (π₂ ++ List.replicate (2 ^ (k * x.length) - π₂.length) false).length =
          2 ^ (k * x.length) := by simp; omega
      have hb := hbuildEq _ _ hq₁ hlen2
      have ht2 : (π₂ ++ List.replicate (2 ^ (k * x.length) - π₂.length) false).take
          (ℓ.eval (encOracleCircuitInst (ttOracleInst x.length)).length) = π₂ := by
        rw [← hπ₂]; exact List.take_left' rfl
      have ht1 : (q₁.take (ℓ.eval (encOracleCircuitInst (ttOracleInst x.length)).length)).length =
          ℓ.eval (encOracleCircuitInst (ttOracleInst x.length)).length := by
        rw [List.length_take, hq₁]; exact Nat.min_eq_left hreqLe
      simp only [V', h16, ↓reduceIte, hb, ht2, hall₂ _ ht1, hidxEq, hbitFalse]
  · constructor
    · intro hxMem; exact absurd hxMem.1 h16
    · intro _
      refine ⟨List.replicate (2 ^ (k * x.length)) false, List.length_replicate, fun q₁ _ => ?_⟩
      simp only [V', h16, ↓reduceIte]

/-- `hardLanguageOracle A` does not belong to `i.o.-SIZE^A[2 ^ n / n]`. -/
theorem hardLanguageOracle_not_mem_ioSIZEOracle (A : Language Bool) :
    hardLanguageOracle A ∉ IoSIZEOracle A (fun n => 2 ^ n / n) := by
  classical
  intro hio
  rw [mem_ioSIZEOracle_iff] at hio
  obtain ⟨n, hn16, C, hCsize, hCcomp⟩ := hio (2 ^ 16)
  set h := singleValuedFS2POracle_avoid A
  have hspec := h.choose_spec.choose_spec.2 (ttOracleInst n)
  set y := hspec.choose
  have hni : IsOracleNonImage A (TTOracle n (2 ^ n / n)) y :=
    hspec.choose_spec.2 (stackOracleLen_lt_two_pow hn16)
  obtain ⟨w, hw⟩ := TTOracle_covers_oracleCircuit A C hCsize
  apply hni.2 w
  refine List.ext_getElem (by simp [hni.1]) fun i hi₁ hi₂ => ?_
  have hiLt : i < 2 ^ n := by simpa using hi₁
  let x : Fin n → Bool := fun k => i.testBit k.val
  have hxIdx : bitsToNatLE (List.ofFn x) = i := by
    apply (eq_iff_forall_testBit_lt (by simpa using bitsToNatLE_lt (l := List.ofFn x)) hiLt).mp
    intro k
    exact testBit_bitsToNatLE_ofFn x k
  have hfin : (⟨i, hiLt⟩ : Fin (2 ^ n)) =
      ⟨bitsToNatLE (List.ofFn x), by simpa using bitsToNatLE_lt (l := List.ofFn x)⟩ :=
    Fin.ext hxIdx.symm
  rw [List.getElem_ofFn, hfin, hw x]
  have hCeval : C.eval (oracleInterpretation A) x 0 = (hardLanguageOracle A).slice n x :=
    congrFun (hCcomp x) 0
  rw [hCeval]
  have hslice : (hardLanguageOracle A).slice n x =
      decide (List.ofFn x ∈ hardLanguageOracle A) := rfl
  rw [hslice]
  have hlenX : (List.ofFn x).length = n := List.length_ofFn
  have hmemIff : List.ofFn x ∈ hardLanguageOracle A ↔ y[i]'hi₂ = true := by
    change (2 ^ 16 ≤ (List.ofFn x).length ∧
      ((h.choose_spec.choose_spec.2 (ttOracleInst (List.ofFn x).length)).choose).getD
        (bitsToNatLE (List.ofFn x)) false = true) ↔ y[i]'hi₂ = true
    rw [hlenX, hxIdx]
    change (2 ^ 16 ≤ n ∧ y.getD i false = true) ↔ y[i]'hi₂ = true
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi₂]
    simp only [hn16, true_and, Option.getD_some]
  by_cases hyt : y[i]'hi₂ = true
  · rw [hyt]; exact decide_eq_true (hmemIff.mpr hyt)
  · have hyf : y[i]'hi₂ = false := Bool.eq_false_iff.mpr hyt
    rw [hyf]; exact decide_eq_false (fun hm => hyt (hmemIff.mp hm))

/-- **Theorem 2 / Corollary L708 (relativized)** (`ECCC_4_4_2024.tex:86-88, 708-710, 724-726`):
for every oracle `A`, `S_2E^A ⊄ i.o.-SIZE^A[2 ^ n / n]`. -/
theorem S2EOracle_not_subset_ioSIZEOracle (A : Language Bool) :
    ¬ (S2EOracle (A : Set (List Bool)) encBits ⊆ IoSIZEOracle A (fun n => 2 ^ n / n)) :=
  fun hsub => hardLanguageOracle_not_mem_ioSIZEOracle A (hsub (hardLanguageOracle_mem_S2EOracle A))

/-- **Theorem 2 / Corollary L708 (unrelativized)** (`ECCC_4_4_2024.tex:86-88, 708-710`):
`S_2E ⊄ i.o.-SIZE[2 ^ n / n]`. -/
theorem S2E_not_subset_ioSIZE :
    ¬ (S2E encBits ⊆ IoSIZE (fun n => 2 ^ n / n)) := by
  rw [← S2EOracle_empty_eq_S2E, ← ioSIZEOracle_empty_eq_ioSIZE]
  exact S2EOracle_not_subset_ioSIZEOracle (0 : Language Bool)

/-- **Corollary 4 (relativized)** (`ECCC_4_4_2024.tex:98-100`):
for every oracle `A`, `Σ_2E^A ∩ Π_2E^A ⊄ i.o.-SIZE^A[2 ^ n / n]`. -/
theorem Sigma2EOracle_inter_Pi2EOracle_not_subset_ioSIZEOracle (A : Language Bool) :
    ¬ (Sigma2EOracle (A : Set (List Bool)) encBits ∩ Pi2EOracle (A : Set (List Bool)) encBits ⊆
      IoSIZEOracle A (fun n => 2 ^ n / n)) :=
  fun hsub =>
    S2EOracle_not_subset_ioSIZEOracle A
      ((S2EOracle_subset_Sigma2EOracle_inter_Pi2EOracle (A : Set (List Bool)) encBits).trans hsub)

/-- **Corollary 4 (unrelativized)** (`ECCC_4_4_2024.tex:98-100`):
`Σ_2E ∩ Π_2E ⊄ i.o.-SIZE[2 ^ n / n]`. -/
theorem Sigma2E_inter_Pi2E_not_subset_ioSIZE :
    ¬ (Sigma2E encBits ∩ Pi2E encBits ⊆ IoSIZE (fun n => 2 ^ n / n)) :=
  fun hsub => S2E_not_subset_ioSIZE ((S2E_subset_Sigma2E_inter_Pi2E encBits).trans hsub)

end Papers.arxiv_2310_17762
