module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nai-Hui Chia, Ching-Yi Lai, Han-Hsuan Lin,
   "Efficient learning of $t$-doped stabilizer states with single-copy measurements",
   arXiv:2308.07014, https://arxiv.org/abs/2308.07014, DOI:
   https://doi.org/10.22331/q-2024-02-12-1250. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2308_07014.StateTomography
public import Papers.arxiv_2308_07014.LearnStabilizerDef
public import CslibFrontier.Probability.Product

import CslibFrontier.Probability.Chernoff
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Suffix Clifford Embedding and Single-Copy Post-Selection (`arXiv:2308.07014`)

This module bridges **Algorithm 1 / Theorem 8** (learning an approximate stabilizer group `S` of
rank `r` with encoding circuit `V = W†`) and **Lemma 9** (single-copy MUB tomography on `n - r`
qubits) strictly within the single-copy Clifford-measurement model `SingleCopyAlgo`:

1. **Suffix circuit embedding (`embedSuffixCircuit`)**: embeds any `(n - r)`-qubit Clifford circuit
   `C` onto the last `n - r` qubits of an `n`-qubit register, acting as `I_r ⊗ U_C` on basis states
   and preserving the `r`-qubit prefix.
2. **Decoded suffix state (`decodedSuffixState`)**: for any `out : StabilizerGeneratorOutput n` and
   unit state `ψ` with `D(ψ, S) < 1`, applying the decoding circuit `W` maps `P_{C(S)} |ψ⟩` onto
   `√p₀ (|0^r⟩ ⊗ |φ⟩)` where `p₀ = 1 - D(ψ, S)²`, `‖φ‖ = 1`, `D(ψ, V(|0^r⟩ ⊗ |φ⟩)) = D(ψ, S)`,
   and measuring `W ++ embedSuffixCircuit (mubCircuit (n - r) k)` produces prefix-zero outcomes
   with exact joint probability `p₀ · mubSamplePMF (n - r) φ (k, suffix)`.
3. **Rejection-sampling post-selection (`postSelectMubStep`, `extractPassing`)**: running `2M`
   independent copies yields at least `M` passing copies with failure probability `≤ exp(-M / 5)`
   via `Cslib.Probability.PMF.pi_sum_le_one_sub_mul` (multiplicative Chernoff bound), and the
   first `M` passing copies satisfy an exact i.i.d. marginalization bound against
   `mubSamplePMF (n - r) φ`.

## Main definitions

* `Papers.arxiv_2308_07014.prefixZero`, `suffixBits`, `joinBits`: prefix/suffix bitstring
  decomposition for `r ≤ n`.
* `Papers.arxiv_2308_07014.embedSuffixGate`, `embedSuffixCircuit`: `(n - r)`-qubit Clifford
  circuit embedding onto qubits `r, ..., n - 1`.
* `Papers.arxiv_2308_07014.decodedSuffixState`: normalized `(n - r)`-qubit state `|φ⟩` extracted
  from `P_{C(S)} |ψ⟩` after decoding `W`.
* `Papers.arxiv_2308_07014.postSelectMubStep`, `extractPassing`: single-copy combined decoding +
  suffix MUB measurement step and classical prefix-zero post-selection.

## Main results

* `Papers.arxiv_2308_07014.eval_embedSuffixCircuit_joinBits`: exact tensor-factor action of
  `embedSuffixCircuit`.
* `Papers.arxiv_2308_07014.decodedSuffixState_dist_eq`: exact trace-distance identity
  `D(|ψ⟩, V(|0^r⟩ ⊗ |φ⟩)) = D(|ψ⟩, S)`.
* `Papers.arxiv_2308_07014.postSelectMubStep_run_prefixZero`: exact Born-rule factorization
  `Pr[(k, joinBits 0 b)] = p₀ · mubSamplePMF (n - r) φ (k, b)`.
* `Papers.arxiv_2308_07014.postSelect_mubShadow_bad_le`: combined Chernoff + i.i.d. shadow
  concentration bound for post-selected single-copy measurements.
-/

namespace Papers.arxiv_2308_07014

open InformationTheory.Coding Matrix
open scoped BigOperators Matrix InnerProductSpace

public section

/-! ### 1. Prefix/suffix bitstring decomposition and suffix Clifford embedding -/

/-- Predicate asserting that the first `r` bits of `y : Fin n → ZMod 2` are all zero. -/
@[expose] def prefixZero {n : ℕ} (r : ℕ) (hr : r ≤ n) (y : Fin n → ZMod 2) : Prop :=
  ∀ i : Fin r, y (Fin.castLE hr i) = 0

instance instDecidablePrefixZero {n : ℕ} (r : ℕ) (hr : r ≤ n) (y : Fin n → ZMod 2) :
    Decidable (prefixZero r hr y) :=
  Fintype.decidableForallFintype

/-- Extract the last `n - r` bits of `y : Fin n → ZMod 2`. -/
def suffixBits {n : ℕ} (r : ℕ) (hr : r ≤ n) (y : Fin n → ZMod 2) : Fin (n - r) → ZMod 2 :=
  fun j ↦ y ⟨r + j.1, by omega⟩

/-- Concatenate an `r`-bit prefix `a` and an `(n - r)`-bit suffix `b` into `Fin n → ZMod 2`. -/
def joinBits {n : ℕ} (r : ℕ) (hr : r ≤ n) (a : Fin r → ZMod 2) (b : Fin (n - r) → ZMod 2) :
    Fin n → ZMod 2 :=
  fun k ↦ if hk : k.1 < r then a ⟨k.1, hk⟩ else b ⟨k.1 - r, by omega⟩

private def splitBitsEquiv {n : ℕ} (r : ℕ) (hr : r ≤ n) :
    (Fin n → ZMod 2) ≃ (Fin r → ZMod 2) × (Fin (n - r) → ZMod 2) where
  toFun y := (fun i ↦ y (Fin.castLE hr i), suffixBits r hr y)
  invFun p := joinBits r hr p.1 p.2
  left_inv y := by
    funext k
    dsimp only [joinBits, suffixBits]
    by_cases hk : k.1 < r
    · simp [hk]
    · simp only [hk, ↓reduceDIte]
      congr 1; ext; dsimp; omega
  right_inv p := by
    rcases p with ⟨a, b⟩
    refine Prod.ext (funext fun i ↦ ?_) (funext fun j ↦ ?_)
    · simp [joinBits, i.2]
    · have hnot : ¬ (r + j.1 < r) := by omega
      simp [joinBits, suffixBits, hnot]

private lemma joinBits_prefix {n : ℕ} (r : ℕ) (hr : r ≤ n) (a : Fin r → ZMod 2)
    (b : Fin (n - r) → ZMod 2) (i : Fin r) :
    joinBits r hr a b (Fin.castLE hr i) = a i := by
  simp [joinBits, i.2]

private lemma joinBits_suffix {n : ℕ} (r : ℕ) (hr : r ≤ n) (a : Fin r → ZMod 2)
    (b : Fin (n - r) → ZMod 2) (j : Fin (n - r)) :
    joinBits r hr a b ⟨r + j.1, by omega⟩ = b j := by
  have hnot : ¬ (r + j.1 < r) := by omega
  simp [joinBits, hnot]

private lemma suffixBits_joinBits {n : ℕ} (r : ℕ) (hr : r ≤ n) (a : Fin r → ZMod 2)
    (b : Fin (n - r) → ZMod 2) :
    suffixBits r hr (joinBits r hr a b) = b := by
  funext j; exact joinBits_suffix r hr a b j

private lemma joinBits_zero_suffix_of_prefixZero {n : ℕ} (r : ℕ) (hr : r ≤ n)
    {y : Fin n → ZMod 2} (hy : prefixZero r hr y) :
    joinBits r hr 0 (suffixBits r hr y) = y := by
  have h1 : (splitBitsEquiv r hr y).1 = 0 := funext hy
  have h2 := (splitBitsEquiv r hr).left_inv y
  change joinBits r hr (splitBitsEquiv r hr y).1 (suffixBits r hr y) = y at h2
  rwa [h1] at h2

/-- Embed an elementary `(n - r)`-qubit Clifford gate onto the suffix qubits `r, ..., n - 1`. -/
def embedSuffixGate {n : ℕ} (r : ℕ) (hr : r ≤ n) : CliffordGate (n - r) → CliffordGate n
  | .hadamard q => .hadamard ⟨r + q.1, by omega⟩
  | .phase q => .phase ⟨r + q.1, by omega⟩
  | .cnot c t hct =>
      .cnot ⟨r + c.1, by omega⟩ ⟨r + t.1, by omega⟩
        (fun h ↦ hct (Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)))

/-- Embed an `(n - r)`-qubit Clifford circuit onto the suffix qubits `r, ..., n - 1`. -/
def embedSuffixCircuit {n : ℕ} (r : ℕ) (hr : r ≤ n) (C : CliffordCircuit (n - r)) :
    CliffordCircuit n :=
  C.map (embedSuffixGate r hr)

/-- Embedding onto suffix qubits preserves circuit length. -/
theorem length_embedSuffixCircuit {n : ℕ} (r : ℕ) (hr : r ≤ n) (C : CliffordCircuit (n - r)) :
    (embedSuffixCircuit r hr C).length = C.length :=
  List.length_map _

private lemma toMatrix_embedSuffixGate_joinBits {n : ℕ} (r : ℕ) (hr : r ≤ n)
    (g : CliffordGate (n - r)) (a a' : Fin r → ZMod 2) (b b' : Fin (n - r) → ZMod 2) :
    (embedSuffixGate r hr g).toMatrix (joinBits r hr a b) (joinBits r hr a' b') =
      if a = a' then g.toMatrix b b' else 0 := by
  cases g with
  | hadamard q =>
      simp only [embedSuffixGate, CliffordGate.toMatrix_hadamard_apply]
      have hiff :
          (∀ j : Fin n, j ≠ ⟨r + q.1, by omega⟩ → joinBits r hr a b j = joinBits r hr a' b' j) ↔
            (a = a' ∧ ∀ j : Fin (n - r), j ≠ q → b j = b' j) := by
        constructor
        · intro h
          refine ⟨funext fun i ↦ ?_, fun j hj ↦ ?_⟩
          · have hne : Fin.castLE hr i ≠ ⟨r + q.1, by omega⟩ := by
              intro heq; have := congrArg Fin.val heq; dsimp at this; omega
            simpa [joinBits_prefix] using h (Fin.castLE hr i) hne
          · have hne : (⟨r + j.1, by omega⟩ : Fin n) ≠ ⟨r + q.1, by omega⟩ := by
              intro heq; apply hj; ext; have := congrArg Fin.val heq; dsimp at this; omega
            simpa [joinBits_suffix] using h ⟨r + j.1, by omega⟩ hne
        · rintro ⟨rfl, hb⟩ k hk
          dsimp only [joinBits]
          split_ifs with hkr
          · rfl
          · refine hb ⟨k.1 - r, by omega⟩ fun heq ↦ hk ?_
            ext; dsimp; have := congrArg Fin.val heq; dsimp at this; omega
      by_cases ha : a = a'
      · subst ha
        simp only [↓reduceIte, true_and] at hiff ⊢
        rw [joinBits_suffix, joinBits_suffix]
        split_ifs with hL hR₁ hR₂
        · rfl
        · exact (hR₁ (hiff.mp hL)).elim
        · exact (hL (hiff.mpr hR₂)).elim
        · rfl
      · have h1 : ¬ ∀ j : Fin n, j ≠ ⟨r + q.1, by omega⟩ →
            joinBits r hr a b j = joinBits r hr a' b' j := fun h ↦ ha (hiff.mp h).1
        simp only [h1, ha, ↓reduceIte]
  | phase q =>
      simp only [embedSuffixGate, CliffordGate.toMatrix_phase_apply]
      have hiff : joinBits r hr a b = joinBits r hr a' b' ↔ a = a' ∧ b = b' := by
        constructor
        · intro h
          have h' := congrArg (splitBitsEquiv r hr) h
          simp only [splitBitsEquiv, Equiv.coe_fn_mk, joinBits_prefix, suffixBits_joinBits] at h'
          exact Prod.mk.inj h'
        · rintro ⟨rfl, rfl⟩; rfl
      by_cases ha : a = a'
      · subst ha
        simp only [↓reduceIte, true_and] at hiff ⊢
        by_cases hb : b = b'
        · subst hb; simp [joinBits_suffix]
        · have h1 : joinBits r hr a b ≠ joinBits r hr a b' := fun h ↦ hb (hiff.mp h)
          simp [h1, hb]
      · have h1 : joinBits r hr a b ≠ joinBits r hr a' b' := fun h ↦ ha (hiff.mp h).1
        simp [h1, ha]
  | cnot c t hct =>
      simp only [embedSuffixGate, CliffordGate.toMatrix_cnot_apply]
      have hupd :
          Function.update (joinBits r hr a' b') ⟨r + t.1, by omega⟩
              (joinBits r hr a' b' ⟨r + t.1, by omega⟩ +
                joinBits r hr a' b' ⟨r + c.1, by omega⟩) =
            joinBits r hr a' (Function.update b' t (b' t + b' c)) := by
        funext k
        by_cases hk : k = ⟨r + t.1, by omega⟩
        · subst hk; simp [joinBits_suffix]
        · rw [Function.update_of_ne hk]
          dsimp only [joinBits]
          split_ifs with hkr
          · rfl
          · have hk' : (⟨k.1 - r, by omega⟩ : Fin (n - r)) ≠ t := by
              intro heq; apply hk; ext; dsimp; have := congrArg Fin.val heq; dsimp at this; omega
            rw [Function.update_of_ne hk']
      rw [hupd]
      have hiff :
          joinBits r hr a b = joinBits r hr a' (Function.update b' t (b' t + b' c)) ↔
            a = a' ∧ b = Function.update b' t (b' t + b' c) := by
        constructor
        · intro h
          have h' := congrArg (splitBitsEquiv r hr) h
          simp only [splitBitsEquiv, Equiv.coe_fn_mk, joinBits_prefix, suffixBits_joinBits] at h'
          exact Prod.mk.inj h'
        · rintro ⟨rfl, hb⟩; rw [hb]
      by_cases ha : a = a'
      · subst ha
        simp only [↓reduceIte, true_and] at hiff ⊢
        split_ifs with hL hR₁ hR₂
        · rfl
        · exact (hR₁ (hiff.mp hL)).elim
        · exact (hL (hiff.mpr hR₂)).elim
        · rfl
      · have h1 : joinBits r hr a b ≠
            joinBits r hr a' (Function.update b' t (b' t + b' c)) := fun h ↦ ha (hiff.mp h).1
        simp only [h1, ha, ↓reduceIte]

private lemma eval_embedSuffixGate_joinBits {n : ℕ} (r : ℕ) (hr : r ≤ n)
    (g : CliffordGate (n - r)) (v : QubitHilbert (Fin n))
    (a : Fin r → ZMod 2) (b : Fin (n - r) → ZMod 2) :
    ((embedSuffixGate r hr g).eval v).ofLp (joinBits r hr a b) =
      (g.toMatrix *ᵥ fun b' ↦ v.ofLp (joinBits r hr a b')) b := by
  rw [CliffordGate.eval_apply, Matrix.mulVec, dotProduct, Matrix.mulVec, dotProduct]
  rw [Fintype.sum_equiv (splitBitsEquiv r hr) _ (fun p ↦
    (embedSuffixGate r hr g).toMatrix (joinBits r hr a b) (joinBits r hr p.1 p.2) *
      v.ofLp (joinBits r hr p.1 p.2)) (fun y ↦ by
        have hy : joinBits r hr (splitBitsEquiv r hr y).1 (splitBitsEquiv r hr y).2 = y :=
          (splitBitsEquiv r hr).left_inv y
        rw [hy])]
  rw [Fintype.sum_prod_type]
  rw [Finset.sum_eq_single a]
  · refine Finset.sum_congr rfl fun b' _ ↦ ?_
    rw [toMatrix_embedSuffixGate_joinBits]
    simp
  · intro a' _ ha'
    refine Finset.sum_eq_zero fun b' _ ↦ ?_
    rw [toMatrix_embedSuffixGate_joinBits]
    simp [Ne.symm ha']
  · intro h; exact (h (Finset.mem_univ _)).elim

/-- Exact tensor-factor action of `embedSuffixCircuit r hr C` on any `n`-qubit state:
for every prefix `a : Fin r → ZMod 2`, the suffix slice transforms by `C.toMatrix`. -/
theorem eval_embedSuffixCircuit_joinBits {n : ℕ} (r : ℕ) (hr : r ≤ n)
    (C : CliffordCircuit (n - r)) (v : QubitHilbert (Fin n))
    (a : Fin r → ZMod 2) (b : Fin (n - r) → ZMod 2) :
    (CliffordCircuit.eval (embedSuffixCircuit r hr C) v).ofLp (joinBits r hr a b) =
      (CliffordCircuit.toMatrix C *ᵥ fun b' ↦ v.ofLp (joinBits r hr a b')) b := by
  induction C generalizing v with
  | nil =>
      simp [embedSuffixCircuit]
  | cons g C ih =>
      simp only [embedSuffixCircuit, List.map_cons, CliffordCircuit.eval_cons,
        CliffordCircuit.toMatrix_cons]
      change ((embedSuffixCircuit r hr C).eval ((embedSuffixGate r hr g).eval v)).ofLp
        (joinBits r hr a b) = _
      rw [ih ((embedSuffixGate r hr g).eval v)]
      have hslice : (fun b' ↦ ((embedSuffixGate r hr g).eval v).ofLp (joinBits r hr a b')) =
          g.toMatrix *ᵥ fun b' ↦ v.ofLp (joinBits r hr a b') :=
        funext fun b' ↦ eval_embedSuffixGate_joinBits r hr g v a b'
      rw [hslice, Matrix.mulVec_mulVec]

/-! ### 2. Exact decoded suffix state and Born-rule factorization -/

private lemma conjPauli_singleZ_codeSubspace_eq {n : ℕ} (out : StabilizerGeneratorOutput n) :
    let W := (decodingCircuitOfGenerators out.rank_le out.gens).val
    ∀ v : QubitHilbert (Fin n),
      v ∈ out.toStabilizerCode.codeSubspace ↔
        ∀ i : Fin out.rank,
          (singleZPauli (Fin.castLE out.rank_le i)).toLin (CliffordCircuit.eval W v) =
            CliffordCircuit.eval W v := by
  intro W v
  let r := out.rank
  let hr := out.rank_le
  let gW : Fin r → PauliOp (Fin n) := fun i ↦ CliffordCircuit.conjPauli W (out.gens i)
  have hgW_sq : ∀ i, gW i * gW i = 1 := fun i ↦ by
    dsimp only [gW]; rw [← CliffordCircuit.conjPauli_mul, out.sq i, CliffordCircuit.conjPauli_one]
  have hgW_comm : ∀ i j, Commute (gW i) (gW j) := fun i j ↦ by
    dsimp only [gW]
    rw [commute_iff_eq, ← CliffordCircuit.conjPauli_mul, ← CliffordCircuit.conjPauli_mul,
      (out.comm i j).eq]
  have hgW_ind : LinearIndependent (ZMod 2) (fun i ↦ (gW i).symplecticVec) := by
    have hfun : (fun i ↦ (gW i).symplecticVec) =
        fun i ↦ CliffordCircuit.sympEquiv W (out.gens i).symplecticVec :=
      funext fun i ↦ (CliffordCircuit.sympEquiv_apply_symplecticVec W (out.gens i)).symm
    rw [hfun]
    exact out.indep.map' (CliffordCircuit.sympEquiv W).toLinearMap
      (LinearEquiv.ker (CliffordCircuit.sympEquiv W))
  let SW : StabilizerCode (Fin n) := stabilizerOfGenerators gW hgW_sq hgW_comm hgW_ind
  let zGen : Fin r → PauliOp (Fin n) := fun i ↦ singleZPauli (Fin.castLE hr i)
  have hz_sq : ∀ i, zGen i * zGen i = 1 := fun i ↦ by
    ext q
    · simp [zGen, singleZPauli_xVec, singleZPauli_zVec]
    · simp [zGen, singleZPauli_xVec]
    · simp only [PauliOp.zVec_mul, Pi.add_apply, PauliOp.zVec_one, Pi.zero_apply, zGen,
        singleZPauli_zVec, Pi.single_apply]
      split_ifs <;> decide
  have hz_comm : ∀ i j, Commute (zGen i) (zGen j) := fun i j ↦ by
    rw [commute_iff_eq]; ext q
    · simp [zGen, singleZPauli_xVec, singleZPauli_zVec]
    · simp [zGen, singleZPauli_xVec]
    · simp [zGen, singleZPauli_zVec, add_comm]
  have hz_ind : LinearIndependent (ZMod 2) (fun i ↦ (zGen i).symplecticVec) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    have hq := congrArg Prod.snd (congrFun hc (Fin.castLE hr i))
    simp only [Finset.sum_apply, Pi.smul_apply, Prod.smul_snd, Prod.snd_sum, Pi.zero_apply,
      Prod.snd_zero, PauliOp.symplecticVec_apply, zGen, singleZPauli_zVec] at hq
    rw [Finset.sum_eq_single i] at hq
    · simpa using hq
    · intro j _ hji
      have hne : Fin.castLE hr i ≠ Fin.castLE hr j := fun h ↦
        hji (Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega))
      simp [Pi.single_eq_of_ne hne]
    · intro h; exact (h (Finset.mem_univ _)).elim
  let SZ : StabilizerCode (Fin n) := stabilizerOfGenerators zGen hz_sq hz_comm hz_ind
  have hmaps := decodingCircuitOfGenerators_maps_span hr out.gens out.sq out.comm out.indep
  have hSZ_le_SW : SZ.stabilizer ≤ SW.stabilizer := by
    intro P hP
    rcases (mem_stabilizerOfGenerators_iff zGen hz_sq hz_comm hz_ind P).mp hP with ⟨c, rfl⟩
    have hmem_cl : pauliProd zGen c ∈ Subgroup.closure (Set.range gW) := by
      have hsub : ∀ i : Fin r, zGen i ∈ Subgroup.closure (Set.range gW) := hmaps
      have hcl_prod : ∀ {k : ℕ} (f : Fin k → PauliOp (Fin n)) (a : Fin k → ZMod 2),
          (∀ i, f i ∈ Subgroup.closure (Set.range gW)) →
          pauliProd f a ∈ Subgroup.closure (Set.range gW) := by
        intro k
        induction k with
        | zero =>
            intro f a _
            have ha0 : a = 0 := funext fun i ↦ Fin.elim0 i
            rw [ha0, pauliProd_zero]
            exact Subgroup.one_mem _
        | succ k ih =>
            intro f a hf
            rw [pauliProd_succ]
            have hrest := ih (fun i ↦ f i.succ) (fun i ↦ a i.succ) (fun i ↦ hf i.succ)
            split_ifs
            · exact Subgroup.mul_mem _ (Subgroup.one_mem _) hrest
            · exact Subgroup.mul_mem _ (hf 0) hrest
      exact hcl_prod zGen c hsub
    have hcl_le : Subgroup.closure (Set.range gW) ≤ SW.stabilizer := by
      rw [Subgroup.closure_le]
      rintro _ ⟨i, rfl⟩
      exact (mem_stabilizerOfGenerators_iff gW hgW_sq hgW_comm hgW_ind (gW i)).mpr
        ⟨Pi.single i 1, pauliProd_single gW i⟩
    exact hcl_le hmem_cl
  have hsymp_eq : SZ.symplecticSubspace = SW.symplecticSubspace := by
    refine Submodule.eq_of_le_of_finrank_eq ?_ ?_
    · intro x hx
      rcases SZ.mem_symplecticSubspace_iff.mp hx with ⟨P, hP, rfl⟩
      exact SW.mem_symplecticSubspace_iff.mpr ⟨P, hSZ_le_SW hP, rfl⟩
    · change stabilizerRank SZ = stabilizerRank SW
      rw [stabilizerRank_stabilizerOfGenerators, stabilizerRank_stabilizerOfGenerators]
  have hstab_eq : SZ.stabilizer = SW.stabilizer := by
    apply le_antisymm hSZ_le_SW
    intro P hP
    have hv : P.symplecticVec ∈ SZ.symplecticSubspace := by
      rw [hsymp_eq]
      exact SW.mem_symplecticSubspace_iff.mpr ⟨P, hP, rfl⟩
    rcases SZ.mem_symplecticSubspace_iff.mp hv with ⟨Q, hQ, hQvec⟩
    obtain ⟨σ, hPQ⟩ := exists_sign_eq_of_symplecticVec_eq (SW.mul_self_eq_one hP)
      (SZ.mul_self_eq_one hQ) hQvec.symm
    have hσ0 : σ = 0 := by
      by_contra hne
      have hσ1 : σ = 1 := by clear * - hne; revert σ hne; decide
      subst hσ1
      have hPQ' : P = PauliOp.negOne * Q := by
        rw [signedPauli_eq] at hPQ
        simpa [show (1 : ZMod 2) ≠ 0 by decide] using hPQ
      have hneg : PauliOp.negOne ∈ SW.stabilizer := by
        have hmul : P * Q ∈ SW.stabilizer := SW.stabilizer.mul_mem hP (hSZ_le_SW hQ)
        rw [hPQ', mul_assoc, SZ.mul_self_eq_one hQ, mul_one] at hmul
        exact hmul
      exact SW.negOne_notMem hneg
    subst hσ0
    rw [signedPauli_eq] at hPQ
    have hPQ' : P = Q := by simpa using hPQ
    exact hPQ' ▸ hQ
  have hconj_act : ∀ (P : PauliOp (Fin n)),
      P.toLin v = v ↔ (CliffordCircuit.conjPauli W P).toLin (CliffordCircuit.eval W v) =
        CliffordCircuit.eval W v := fun P ↦ by
    have hunit : (CliffordCircuit.toMatrix W)ᴴ * CliffordCircuit.toMatrix W = 1 := by
      simpa only [Matrix.star_eq_conjTranspose] using
        (Matrix.mem_unitaryGroup_iff').mp (CliffordCircuit.toMatrix_mem_unitaryGroup W)
    have hact : (CliffordCircuit.conjPauli W P).toLin (CliffordCircuit.eval W v) =
        CliffordCircuit.eval W (P.toLin v) := by
      ext x
      rw [PauliOp.toLin_def, CliffordCircuit.eval_apply, PauliOp.toLin_def]
      change ((CliffordCircuit.conjPauli W P).toMatrix *ᵥ (CliffordCircuit.eval W v).ofLp) x =
        (CliffordCircuit.toMatrix W *ᵥ (P.toMatrix *ᵥ v.ofLp)) x
      rw [CliffordCircuit.eval_apply, ← CliffordCircuit.toMatrix_mul_pauli_mul_conjTranspose,
        Matrix.mulVec_mulVec, Matrix.mul_assoc, Matrix.mul_assoc, hunit, Matrix.mul_one,
        ← Matrix.mulVec_mulVec]
    rw [hact]
    exact ⟨fun h ↦ by rw [h], fun h ↦ (CliffordCircuit.eval W).injective h⟩
  constructor
  · intro hv i
    have hzi_SW : zGen i ∈ SW.stabilizer := hSZ_le_SW
      ((mem_stabilizerOfGenerators_iff zGen hz_sq hz_comm hz_ind (zGen i)).mpr
        ⟨Pi.single i 1, pauliProd_single zGen i⟩)
    rcases (mem_stabilizerOfGenerators_iff gW hgW_sq hgW_comm hgW_ind _).mp hzi_SW with ⟨c, hc⟩
    have hc' : CliffordCircuit.conjPauli W (pauliProd out.gens c) = zGen i := by
      rw [conjPauli_pauliProd]; exact hc
    have hmemS : pauliProd out.gens c ∈ out.toStabilizerCode.stabilizer := by
      rw [StabilizerGeneratorOutput.toStabilizerCode_eq]
      exact (mem_stabilizerOfGenerators_iff out.gens out.sq out.comm out.indep _).mpr ⟨c, rfl⟩
    have hfix : (pauliProd out.gens c).toLin v = v :=
      StabilizerCode.mem_codeSubspace_iff.mp hv _ hmemS
    change (zGen i).toLin (CliffordCircuit.eval W v) = CliffordCircuit.eval W v
    rw [← hc']
    exact (hconj_act _).mp hfix
  · intro hZ
    rw [StabilizerCode.mem_codeSubspace_iff]
    intro P hP
    rw [StabilizerGeneratorOutput.toStabilizerCode_eq] at hP
    rcases (mem_stabilizerOfGenerators_iff out.gens out.sq out.comm out.indep P).mp hP with ⟨c, rfl⟩
    have hconj_mem : CliffordCircuit.conjPauli W (pauliProd out.gens c) ∈ SZ.stabilizer := by
      rw [hstab_eq, conjPauli_pauliProd]
      exact (mem_stabilizerOfGenerators_iff gW hgW_sq hgW_comm hgW_ind _).mpr ⟨c, rfl⟩
    rcases (mem_stabilizerOfGenerators_iff zGen hz_sq hz_comm hz_ind _).mp hconj_mem with ⟨d, hd⟩
    rw [hconj_act, ← hd]
    have hprod_fix : ∀ {k : ℕ} (f : Fin k → PauliOp (Fin n)) (a : Fin k → ZMod 2),
        (∀ j, (f j).toLin (CliffordCircuit.eval W v) = CliffordCircuit.eval W v) →
        (pauliProd f a).toLin (CliffordCircuit.eval W v) = CliffordCircuit.eval W v := by
      intro k
      induction k with
      | zero =>
          intro f a _
          have ha0 : a = 0 := funext fun j ↦ Fin.elim0 j
          rw [ha0, pauliProd_zero, PauliOp.toLin_one]; rfl
      | succ k ih =>
          intro f a hf
          rw [pauliProd_succ, PauliOp.toLin_mul]
          change ((if a 0 = 0 then (1 : PauliOp (Fin n)) else f 0).toLin
            ((pauliProd (fun j ↦ f j.succ) (fun j ↦ a j.succ)).toLin (CliffordCircuit.eval W v))) =
              CliffordCircuit.eval W v
          rw [ih (fun j ↦ f j.succ) (fun j ↦ a j.succ) (fun j ↦ hf j.succ)]
          split_ifs
          · rw [PauliOp.toLin_one]; rfl
          · exact hf 0
    exact hprod_fix zGen d hZ

/-- Unnormalized suffix projection `rawφ(b) = (W ψ)(0^r ‖ b)` of a state `ψ` after applying the
decoding circuit `W` of `out`. -/
noncomputable def decodedSuffixRaw {n : ℕ} (out : StabilizerGeneratorOutput n)
    (ψ : QubitHilbert (Fin n)) : QubitHilbert (Fin (n - out.rank)) :=
  let W := (decodingCircuitOfGenerators out.rank_le out.gens).val
  WithLp.toLp 2 fun b : Fin (n - out.rank) → ZMod 2 ↦
    (CliffordCircuit.eval W ψ).ofLp (joinBits out.rank out.rank_le 0 b)

/-- Exact projection identity: decoding `P_{C(S)} |ψ⟩` yields `|0^r⟩ ⊗ decodedSuffixRaw out ψ`. -/
theorem eval_decoding_starProjection_eq {n : ℕ} (out : StabilizerGeneratorOutput n)
    (ψ : QubitHilbert (Fin n)) :
    let _ : out.toStabilizerCode.codeSubspace.HasOrthogonalProjection :=
      Submodule.HasOrthogonalProjection.ofCompleteSpace _
    let W := (decodingCircuitOfGenerators out.rank_le out.gens).val
    CliffordCircuit.eval W (out.toStabilizerCode.codeSubspace.starProjection ψ) =
      padZeroKet out.rank out.rank_le (decodedSuffixRaw out ψ) := by
  dsimp only
  let _ : out.toStabilizerCode.codeSubspace.HasOrthogonalProjection :=
    Submodule.HasOrthogonalProjection.ofCompleteSpace _
  let W := (decodingCircuitOfGenerators out.rank_le out.gens).val
  let V := CliffordCircuit.inv W
  let χ := CliffordCircuit.eval W ψ
  let u := padZeroKet out.rank out.rank_le (decodedSuffixRaw out ψ)
  have hu_stab : ∀ i : Fin out.rank,
      (singleZPauli (Fin.castLE out.rank_le i)).toLin u = u := by
    intro i
    ext x
    rw [PauliOp.toLin_def]
    change ((singleZPauli (Fin.castLE out.rank_le i)).toMatrix *ᵥ u.ofLp) x = u.ofLp x
    rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single x]
    · simp only [PauliOp.toMatrix_apply, singleZPauli_xVec, add_zero, ↓reduceIte,
        singleZPauli_phase, ZMod.val_zero, pow_zero, one_mul, singleZPauli_zVec]
      rw [Finset.prod_eq_single (Fin.castLE out.rank_le i)]
      · by_cases hx : prefixZero out.rank out.rank_le x
        · simp [hx i]
        · have hnot : ¬ ∀ j : Fin out.rank, x (Fin.castLE out.rank_le j) = 0 := hx
          have hu0 : u.ofLp x = 0 := by
            dsimp only [u]; rw [padZeroKet_apply]; simp [hnot]
          simp [hu0]
      · intro q _ hq; simp [Pi.single_eq_of_ne hq]
      · intro h; exact (h (Finset.mem_univ _)).elim
    · intro y _ hy
      simp [PauliOp.toMatrix_apply, singleZPauli_xVec, Ne.symm hy]
    · intro h; exact (h (Finset.mem_univ _)).elim
  have hVu_mem : CliffordCircuit.eval V u ∈ out.toStabilizerCode.codeSubspace := by
    rw [conjPauli_singleZ_codeSubspace_eq out]
    simpa [V, W] using hu_stab
  have horth_Vu : ∀ w ∈ out.toStabilizerCode.codeSubspace,
      inner ℂ w (ψ - CliffordCircuit.eval V u) = 0 := by
    intro w hw
    have hw_stab := (conjPauli_singleZ_codeSubspace_eq out w).mp hw
    obtain ⟨φw, _, hWw⟩ := eq_padZeroKet_of_stabilized_by_singleZ out.rank_le hw_stab
    have hinner_eq : inner ℂ w (ψ - CliffordCircuit.eval V u) =
        inner ℂ (CliffordCircuit.eval W w) (χ - u) := by
      have h1 := ((CliffordCircuit.eval W).inner_map_map w (ψ - CliffordCircuit.eval V u)).symm
      rw [map_sub] at h1
      simpa [χ, V, W] using h1
    rw [hinner_eq, hWw, PiLp.inner_apply]
    refine Finset.sum_eq_zero fun x _ ↦ ?_
    by_cases hx : prefixZero out.rank out.rank_le x
    · have hxu : (χ - u).ofLp x = 0 := by
        rw [PiLp.sub_apply]
        dsimp only [u]
        rw [padZeroKet_apply]
        split_ifs with hcond
        · have hjoin : joinBits out.rank out.rank_le 0 (suffixBits out.rank out.rank_le x) = x :=
            joinBits_zero_suffix_of_prefixZero out.rank out.rank_le hx
          change χ.ofLp x - χ.ofLp (joinBits out.rank out.rank_le 0
              (suffixBits out.rank out.rank_le x)) = 0
          rw [hjoin, sub_self]
        · exact (hcond hx).elim
      rw [hxu, RCLike.inner_apply, zero_mul]
    · have hnot : ¬ ∀ i : Fin out.rank, x (Fin.castLE out.rank_le i) = 0 := hx
      have hwx : (padZeroKet out.rank out.rank_le φw).ofLp x = 0 := by
        rw [padZeroKet_apply]; simp [hnot]
      rw [hwx, RCLike.inner_apply, map_zero, mul_zero]
  have hproj_eq : out.toStabilizerCode.codeSubspace.starProjection ψ =
      CliffordCircuit.eval V u := by
    let P := out.toStabilizerCode.codeSubspace.starProjection
    let d := ψ - CliffordCircuit.eval V u
    have hPd_zero : P d = 0 := by
      have h1 : inner ℂ (P d) d = 0 :=
        horth_Vu (P d) (out.toStabilizerCode.codeSubspace.starProjection_apply_mem d)
      have h2 : inner ℂ (P d) (d - P d) = 0 :=
        Submodule.sub_starProjection_mem_orthogonal d (P d)
          (out.toStabilizerCode.codeSubspace.starProjection_apply_mem d)
      rw [inner_sub_right, h1, zero_sub, neg_eq_zero] at h2
      exact inner_self_eq_zero.mp h2
    calc P ψ = P (CliffordCircuit.eval V u + d) := by dsimp only [d]; rw [add_sub_cancel]
      _ = P (CliffordCircuit.eval V u) + P d := map_add _ _ _
      _ = CliffordCircuit.eval V u + 0 := by
          rw [Submodule.starProjection_eq_self_iff.mpr hVu_mem, hPd_zero]
      _ = CliffordCircuit.eval V u := add_zero _
  rw [hproj_eq]
  exact CliffordCircuit.eval_eval_inv W u

/-- Exact norm of `decodedSuffixRaw out ψ`: `‖decodedSuffixRaw out ψ‖ = √(1 - D(ψ, S)²)`. -/
theorem norm_decodedSuffixRaw {n : ℕ} (out : StabilizerGeneratorOutput n)
    {ψ : QubitHilbert (Fin n)} (hψ : ‖ψ‖ = 1) :
    ‖decodedSuffixRaw out ψ‖ = Real.sqrt (1 - stateGroupDist ψ out.toStabilizerCode ^ 2) := by
  let _ : out.toStabilizerCode.codeSubspace.HasOrthogonalProjection :=
    Submodule.HasOrthogonalProjection.ofCompleteSpace _
  have h1 := congrArg norm (eval_decoding_starProjection_eq out ψ)
  simp only [CliffordCircuit.norm_eval, norm_padZeroKet] at h1
  rw [← h1, stateGroupDist_eq_sqrt_one_sub_proj hψ]
  have hle : ‖out.toStabilizerCode.codeSubspace.starProjection ψ‖ ≤ 1 :=
    (out.toStabilizerCode.codeSubspace.norm_starProjection_apply_le ψ).trans_eq hψ
  have hnn : 0 ≤ 1 - ‖out.toStabilizerCode.codeSubspace.starProjection ψ‖ ^ 2 := by
    nlinarith [norm_nonneg (out.toStabilizerCode.codeSubspace.starProjection ψ)]
  rw [Real.sq_sqrt hnn, sub_sub_cancel, Real.sqrt_sq (norm_nonneg _)]

/-- Normalized `(n - out.rank)`-qubit suffix state extracted from `P_{C(S)} |ψ⟩`. -/
noncomputable def decodedSuffixState {n : ℕ} (out : StabilizerGeneratorOutput n)
    (ψ : QubitHilbert (Fin n)) : QubitHilbert (Fin (n - out.rank)) :=
  normalizeState (decodedSuffixRaw out ψ)

/-- `decodedSuffixState out ψ` is always a unit vector. -/
theorem norm_decodedSuffixState {n : ℕ} (out : StabilizerGeneratorOutput n)
    (ψ : QubitHilbert (Fin n)) :
    ‖decodedSuffixState out ψ‖ = 1 :=
  norm_normalizeState _

/-- Exact scaling relation `(W ψ)(0^r ‖ b) = √(1 - D(ψ, S)²) · φ(b)` when `D(ψ, S) < 1`. -/
theorem eval_decoding_joinBits_zero {n : ℕ} (out : StabilizerGeneratorOutput n)
    {ψ : QubitHilbert (Fin n)} (hψ : ‖ψ‖ = 1)
    (hdist : stateGroupDist ψ out.toStabilizerCode < 1) (b : Fin (n - out.rank) → ZMod 2) :
    let W := (decodingCircuitOfGenerators out.rank_le out.gens).val
    (CliffordCircuit.eval W ψ).ofLp (joinBits out.rank out.rank_le 0 b) =
      ((Real.sqrt (1 - stateGroupDist ψ out.toStabilizerCode ^ 2) : ℝ) : ℂ) *
        (decodedSuffixState out ψ).ofLp b := by
  dsimp only
  have hd_nn : 0 ≤ stateGroupDist ψ out.toStabilizerCode := by
    rw [stateGroupDist_eq_sqrt_one_sub_proj hψ]; exact Real.sqrt_nonneg _
  have hp0_pos : 0 < 1 - stateGroupDist ψ out.toStabilizerCode ^ 2 := by nlinarith
  have hnorm : ‖decodedSuffixRaw out ψ‖ =
      Real.sqrt (1 - stateGroupDist ψ out.toStabilizerCode ^ 2) :=
    norm_decodedSuffixRaw out hψ
  have hne : ‖decodedSuffixRaw out ψ‖ ≠ 0 := by
    rw [hnorm]; exact (Real.sqrt_pos.mpr hp0_pos).ne'
  rw [decodedSuffixState, normalizeState_of_ne_zero hne, PiLp.smul_apply, smul_eq_mul, hnorm,
    ← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ (Real.sqrt_pos.mpr hp0_pos).ne',
    Complex.ofReal_one, one_mul]
  rfl

/-- Exact trace-distance identity between `|ψ⟩` and the decoded approximation
`V (|0^r⟩ ⊗ |φ⟩)`: $D(|\psi\rangle, V(|0^r\rangle \otimes |\phi\rangle)) = D(|\psi\rangle, S)$. -/
theorem decodedSuffixState_dist_eq {n : ℕ} (out : StabilizerGeneratorOutput n)
    {ψ : QubitHilbert (Fin n)} (hψ : ‖ψ‖ = 1)
    (hdist : stateGroupDist ψ out.toStabilizerCode < 1) :
    let V := CliffordCircuit.inv (decodingCircuitOfGenerators out.rank_le out.gens).val
    Cslib.Quantum.traceDistance (Cslib.Quantum.pureState ψ)
      (Cslib.Quantum.pureState
        (CliffordCircuit.eval V (padZeroKet out.rank out.rank_le (decodedSuffixState out ψ)))) =
      stateGroupDist ψ out.toStabilizerCode := by
  dsimp only
  let _ : out.toStabilizerCode.codeSubspace.HasOrthogonalProjection :=
    Submodule.HasOrthogonalProjection.ofCompleteSpace _
  let W := (decodingCircuitOfGenerators out.rank_le out.gens).val
  let V := CliffordCircuit.inv W
  have hV_norm : ‖CliffordCircuit.eval V
      (padZeroKet out.rank out.rank_le (decodedSuffixState out ψ))‖ = 1 := by
    rw [CliffordCircuit.norm_eval, norm_padZeroKet, norm_decodedSuffixState]
  rw [traceDistance_pureState hψ hV_norm]
  have hd_nn : 0 ≤ stateGroupDist ψ out.toStabilizerCode := by
    rw [stateGroupDist_eq_sqrt_one_sub_proj hψ]; exact Real.sqrt_nonneg _
  have hp0_pos : 0 < 1 - stateGroupDist ψ out.toStabilizerCode ^ 2 := by nlinarith
  have hnorm : ‖decodedSuffixRaw out ψ‖ =
      Real.sqrt (1 - stateGroupDist ψ out.toStabilizerCode ^ 2) :=
    norm_decodedSuffixRaw out hψ
  have hne : ‖decodedSuffixRaw out ψ‖ ≠ 0 := by
    rw [hnorm]; exact (Real.sqrt_pos.mpr hp0_pos).ne'
  have hscale :
      CliffordCircuit.eval V (padZeroKet out.rank out.rank_le (decodedSuffixState out ψ)) =
        ((‖decodedSuffixRaw out ψ‖⁻¹ : ℝ) : ℂ) •
          out.toStabilizerCode.codeSubspace.starProjection ψ := by
    have h1 := eval_decoding_starProjection_eq out ψ
    have h2 : out.toStabilizerCode.codeSubspace.starProjection ψ =
        CliffordCircuit.eval V (padZeroKet out.rank out.rank_le (decodedSuffixRaw out ψ)) := by
      have h := congrArg (CliffordCircuit.eval V) h1
      simpa [V, W] using h
    rw [h2, ← map_smul]
    congr 1
    ext x
    rw [padZeroKet_apply, PiLp.smul_apply, smul_eq_mul, padZeroKet_apply,
      decodedSuffixState, normalizeState_of_ne_zero hne]
    split_ifs <;> simp
  have hinner_norm : ‖inner ℂ ψ (CliffordCircuit.eval V
      (padZeroKet out.rank out.rank_le (decodedSuffixState out ψ)))‖ =
      ‖decodedSuffixRaw out ψ‖ := by
    rw [hscale, inner_smul_right]
    have horth : inner ℂ (ψ - out.toStabilizerCode.codeSubspace.starProjection ψ)
        (out.toStabilizerCode.codeSubspace.starProjection ψ) = 0 :=
      inner_eq_zero_symm.mp (Submodule.sub_starProjection_mem_orthogonal ψ _
        (out.toStabilizerCode.codeSubspace.starProjection_apply_mem ψ))
    rw [inner_sub_left, sub_eq_zero] at horth
    rw [horth, inner_self_eq_norm_sq_to_K]
    have hproj_norm : ‖out.toStabilizerCode.codeSubspace.starProjection ψ‖ =
        ‖decodedSuffixRaw out ψ‖ := by
      have h1 := congrArg norm (eval_decoding_starProjection_eq out ψ)
      simpa [CliffordCircuit.norm_eval, norm_padZeroKet] using h1
    rw [hproj_norm, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)), norm_pow, RCLike.norm_ofReal,
      abs_of_nonneg (norm_nonneg _), sq, ← mul_assoc, inv_mul_cancel₀ hne, one_mul]
  rw [hinner_norm, hnorm, Real.sq_sqrt hp0_pos.le, sub_sub_cancel, Real.sqrt_sq hd_nn]

/-- Re-encoding via `V (|0^r⟩ ⊗ ·)` preserves pairwise trace distance between pure states. -/
theorem traceDistance_reencode_eq {n r : ℕ} (hr : r ≤ n) (V : CliffordCircuit n)
    {φ₁ φ₂ : QubitHilbert (Fin (n - r))} (hφ₁ : ‖φ₁‖ = 1) (hφ₂ : ‖φ₂‖ = 1) :
    Cslib.Quantum.traceDistance
        (Cslib.Quantum.pureState (CliffordCircuit.eval V (padZeroKet r hr φ₁)))
        (Cslib.Quantum.pureState (CliffordCircuit.eval V (padZeroKet r hr φ₂))) =
      Cslib.Quantum.traceDistance (Cslib.Quantum.pureState φ₁) (Cslib.Quantum.pureState φ₂) := by
  have h1 : ‖CliffordCircuit.eval V (padZeroKet r hr φ₁)‖ = 1 := by
    rw [CliffordCircuit.norm_eval, norm_padZeroKet, hφ₁]
  have h2 : ‖CliffordCircuit.eval V (padZeroKet r hr φ₂)‖ = 1 := by
    rw [CliffordCircuit.norm_eval, norm_padZeroKet, hφ₂]
  rw [traceDistance_pureState h1 h2, traceDistance_pureState hφ₁ hφ₂]
  have hinner : inner ℂ (CliffordCircuit.eval V (padZeroKet r hr φ₁))
      (CliffordCircuit.eval V (padZeroKet r hr φ₂)) = inner ℂ φ₁ φ₂ := by
    rw [(CliffordCircuit.eval V).inner_map_map, PiLp.inner_apply, PiLp.inner_apply]
    rw [Fintype.sum_equiv (splitBitsEquiv r hr) _ (fun p ↦
      inner ℂ ((padZeroKet r hr φ₁).ofLp (joinBits r hr p.1 p.2))
        ((padZeroKet r hr φ₂).ofLp (joinBits r hr p.1 p.2))) (fun y ↦ by
          have hy : joinBits r hr (splitBitsEquiv r hr y).1 (splitBitsEquiv r hr y).2 = y :=
            (splitBitsEquiv r hr).left_inv y
          rw [hy])]
    rw [Fintype.sum_prod_type, Finset.sum_eq_single (0 : Fin r → ZMod 2)]
    · refine Finset.sum_congr rfl fun b _ ↦ ?_
      simp [padZeroKet_apply, joinBits_prefix, joinBits_suffix]
    · intro a _ ha
      refine Finset.sum_eq_zero fun b _ ↦ ?_
      have hnot : ¬ ∀ i : Fin r, joinBits r hr a b (Fin.castLE hr i) = 0 := by
        simpa [joinBits_prefix, funext_iff, Pi.zero_apply] using ha
      simp [padZeroKet_apply, hnot]
    · intro h; exact (h (Finset.mem_univ _)).elim
  rw [hinner]

/-- Exact Born-rule factorization for measuring `W ++ embedSuffixCircuit (mubCircuit (n-r) k)`:
for every `k` and suffix `b`, the probability of `(0^r ‖ b)` equals
`(1 - D(ψ, S)²) · cliffordMeasure (mubCircuit (n-r) k) φ b`. -/
theorem cliffordMeasure_decode_embedSuffix_joinBits_zero {n : ℕ}
    (out : StabilizerGeneratorOutput n) {ψ : QubitHilbert (Fin n)} (hψ : ‖ψ‖ = 1)
    (hdist : stateGroupDist ψ out.toStabilizerCode < 1)
    (C : CliffordCircuit (n - out.rank)) (b : Fin (n - out.rank) → ZMod 2) :
    let W := (decodingCircuitOfGenerators out.rank_le out.gens).val
    cliffordMeasure (W ++ embedSuffixCircuit out.rank out.rank_le C) ψ hψ
        (joinBits out.rank out.rank_le 0 b) =
      ENNReal.ofReal (1 - stateGroupDist ψ out.toStabilizerCode ^ 2) *
        cliffordMeasure C (decodedSuffixState out ψ) (norm_decodedSuffixState out ψ) b := by
  dsimp only
  let W := (decodingCircuitOfGenerators out.rank_le out.gens).val
  have hd_nn : 0 ≤ stateGroupDist ψ out.toStabilizerCode := by
    rw [stateGroupDist_eq_sqrt_one_sub_proj hψ]; exact Real.sqrt_nonneg _
  have hp0_nn : 0 ≤ 1 - stateGroupDist ψ out.toStabilizerCode ^ 2 := by nlinarith
  rw [cliffordMeasure_apply, cliffordMeasure_apply, ← ENNReal.ofReal_mul hp0_nn]
  congr 1
  rw [CliffordCircuit.eval_append, eval_embedSuffixCircuit_joinBits]
  have hslice : (fun b' ↦ (CliffordCircuit.eval W ψ).ofLp (joinBits out.rank out.rank_le 0 b')) =
      ((Real.sqrt (1 - stateGroupDist ψ out.toStabilizerCode ^ 2) : ℝ) : ℂ) •
        (decodedSuffixState out ψ).ofLp :=
    funext fun b' ↦ eval_decoding_joinBits_zero out hψ hdist b'
  rw [hslice, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow,
    Complex.norm_real, Real.norm_eq_abs, sq_abs, Real.sq_sqrt hp0_nn, CliffordCircuit.eval_apply]

/-! ### 3. Single-copy post-selected MUB shadow step and Chernoff + i.i.d. marginalization -/

/-- One single-copy Clifford measurement applying a fixed decoding circuit `W` followed by a
uniformly random `(n - r)`-qubit MUB circuit embedded on the suffix qubits `r, ..., n - 1`. -/
noncomputable def postSelectMubStep {n : ℕ} (r : ℕ) (hr : r ≤ n) (W : CliffordCircuit n) :
    SingleCopyAlgo n (Fin (2 ^ (n - r) + 1) × (Fin n → ZMod 2)) :=
  .sampleUniform (2 ^ (n - r) + 1) (Nat.succ_pos _) fun k ↦
    .measureClifford (W ++ embedSuffixCircuit r hr (mubCircuit (n - r) k))
      (decodingCircuitOfGenerators le_rfl (mubGen (n - r) k)).ops
      fun y ↦ .done (k, y) 0

/-- `postSelectMubStep` consumes a single copy of the quantum state. -/
theorem sampleCount_postSelectMubStep {n : ℕ} (r : ℕ) (hr : r ≤ n) (W : CliffordCircuit n) :
    (postSelectMubStep r hr W).sampleCount = 1 := by
  simp only [postSelectMubStep, SingleCopyAlgo.sampleCount_sampleUniform,
    SingleCopyAlgo.sampleCount_measureClifford, SingleCopyAlgo.sampleCount_done,
    Finset.sup_const (Finset.univ_nonempty (α := Fin n → ZMod 2)), add_zero,
    Finset.sup_const (Finset.univ_nonempty (α := Fin (2 ^ (n - r) + 1)))]

/-- Runtime bound for one `postSelectMubStep` (using precomputed `W`). -/
theorem timeCost_postSelectMubStep_le {n : ℕ} (r : ℕ) (hr : r ≤ n) (W : CliffordCircuit n) :
    (postSelectMubStep r hr W).timeCost ≤
      14 * (n - r) ^ 3 + 3 * (n - r) ^ 2 + 11 * (n - r) + W.length + n + 2 := by
  simp only [postSelectMubStep, SingleCopyAlgo.timeCost_sampleUniform,
    SingleCopyAlgo.timeCost_measureClifford, SingleCopyAlgo.timeCost_done,
    Finset.sup_const (Finset.univ_nonempty (α := Fin n → ZMod 2)), add_zero,
    List.length_append, length_embedSuffixCircuit]
  have hlog : Nat.log 2 (2 ^ (n - r) + 1) ≤ (n - r) + 1 := by
    have hlt : 2 ^ (n - r) + 1 < 2 ^ ((n - r) + 2) := by
      have hpow : 2 ^ ((n - r) + 2) = 4 * 2 ^ (n - r) := by rw [pow_add]; ring
      have h1 : 1 ≤ 2 ^ (n - r) := Nat.one_le_two_pow
      omega
    have hne : 2 ^ (n - r) + 1 ≠ 0 := Nat.add_one_ne_zero _
    have h1 : Nat.log 2 (2 ^ (n - r) + 1) < (n - r) + 2 := Nat.log_lt_of_lt_pow hne hlt
    omega
  have hsup : Finset.univ.sup (fun k : Fin (2 ^ (n - r) + 1) ↦
      (decodingCircuitOfGenerators le_rfl (mubGen (n - r) k)).ops +
        (W.length + (mubCircuit (n - r) k).length) + n) ≤
      14 * (n - r) ^ 3 + 3 * (n - r) ^ 2 + 10 * (n - r) + W.length + n := by
    refine Finset.sup_le fun k _ ↦ ?_
    have h1 := mubCircuit_ops_le (n - r) k
    have h2 := mubCircuit_length_le (n - r) k
    linarith
  linarith

/-- Exact probability of a prefix-zero outcome `(k, 0^r ‖ b)` under `postSelectMubStep`. -/
theorem postSelectMubStep_run_prefixZero {n : ℕ} (out : StabilizerGeneratorOutput n)
    {ψ : QubitHilbert (Fin n)} (hψ : ‖ψ‖ = 1)
    (hdist : stateGroupDist ψ out.toStabilizerCode < 1)
    (k : Fin (2 ^ (n - out.rank) + 1)) (b : Fin (n - out.rank) → ZMod 2) :
    let W := (decodingCircuitOfGenerators out.rank_le out.gens).val
    (postSelectMubStep out.rank out.rank_le W).run ψ hψ
        (k, joinBits out.rank out.rank_le 0 b) =
      ENNReal.ofReal (1 - stateGroupDist ψ out.toStabilizerCode ^ 2) *
        mubSamplePMF (n - out.rank) (decodedSuffixState out ψ)
          (norm_decodedSuffixState out ψ) (k, b) := by
  dsimp only
  let W := (decodingCircuitOfGenerators out.rank_le out.gens).val
  rw [mubSamplePMF_apply]
  simp only [postSelectMubStep, SingleCopyAlgo.run_sampleUniform,
    SingleCopyAlgo.run_measureClifford, SingleCopyAlgo.run_done, PMF.bind_apply, tsum_fintype]
  rw [Finset.sum_eq_single k]
  · rw [Cslib.Probability.PMF.uniformOfFintype_apply, Fintype.card_fin]
    rw [Finset.sum_eq_single (joinBits out.rank out.rank_le 0 b)]
    · rw [PMF.pure_apply_self, mul_one,
        cliffordMeasure_decode_embedSuffix_joinBits_zero out hψ hdist]
      ring
    · intro y _ hy
      have hne : (k, y) ≠ (k, joinBits out.rank out.rank_le 0 b) :=
        fun h ↦ hy (Prod.mk.inj h).2
      simp [PMF.pure_apply, Ne.symm hne]
    · intro h; exact (h (Finset.mem_univ _)).elim
  · intro k' _ hk'
    have h0 : (∑ y : Fin n → ZMod 2,
        cliffordMeasure
          (W ++ embedSuffixCircuit out.rank out.rank_le (mubCircuit (n - out.rank) k'))
          ψ hψ y * PMF.pure (k', y) (k, joinBits out.rank out.rank_le 0 b)) = 0 :=
      Finset.sum_eq_zero fun y _ ↦ by
        have hne : (k', y) ≠ (k, joinBits out.rank out.rank_le 0 b) :=
          fun h ↦ hk' (Prod.mk.inj h).1
        simp [PMF.pure_apply, Ne.symm hne]
    rw [h0, mul_zero]
  · intro h; exact (h (Finset.mem_univ _)).elim

/-- Total probability of obtaining a prefix-zero outcome in `postSelectMubStep` equals
`1 - D(ψ, S)²`. -/
theorem postSelectMubStep_prefixZero_prob {n : ℕ} (out : StabilizerGeneratorOutput n)
    {ψ : QubitHilbert (Fin n)} (hψ : ‖ψ‖ = 1)
    (hdist : stateGroupDist ψ out.toStabilizerCode < 1) :
    let W := (decodingCircuitOfGenerators out.rank_le out.gens).val
    (∑ ω : Fin (2 ^ (n - out.rank) + 1) × (Fin n → ZMod 2),
      if prefixZero out.rank out.rank_le ω.2 then
        (postSelectMubStep out.rank out.rank_le W).run ψ hψ ω
      else 0) =
      ENNReal.ofReal (1 - stateGroupDist ψ out.toStabilizerCode ^ 2) := by
  dsimp only
  let W := (decodingCircuitOfGenerators out.rank_le out.gens).val
  let m := n - out.rank
  let e : (Fin (2 ^ m + 1) × (Fin n → ZMod 2)) ≃
      Fin (2 ^ m + 1) × ((Fin out.rank → ZMod 2) × (Fin m → ZMod 2)) :=
    Equiv.prodCongr (Equiv.refl _) (splitBitsEquiv out.rank out.rank_le)
  rw [Fintype.sum_equiv e _ (fun p ↦
    if p.2.1 = 0 then
      (postSelectMubStep out.rank out.rank_le W).run ψ hψ
        (p.1, joinBits out.rank out.rank_le 0 p.2.2)
    else 0) (fun ω ↦ by
      have he1 : (e ω).1 = ω.1 := rfl
      have he21 : (e ω).2.1 = (splitBitsEquiv out.rank out.rank_le ω.2).1 := rfl
      have he22 : (e ω).2.2 = (splitBitsEquiv out.rank out.rank_le ω.2).2 := rfl
      rw [he1, he21, he22]
      have hiff : prefixZero out.rank out.rank_le ω.2 ↔
          (splitBitsEquiv out.rank out.rank_le ω.2).1 = 0 := by
        simp [prefixZero, splitBitsEquiv, funext_iff]
      by_cases h : prefixZero out.rank out.rank_le ω.2
      · have h0 := hiff.mp h
        have hjoin : joinBits out.rank out.rank_le 0 (splitBitsEquiv out.rank out.rank_le ω.2).2 =
            ω.2 := joinBits_zero_suffix_of_prefixZero out.rank out.rank_le h
        simp only [h, h0, ↓reduceIte, hjoin]
        rfl
      · have h0 : (splitBitsEquiv out.rank out.rank_le ω.2).1 ≠ 0 := fun heq ↦ h (hiff.mpr heq)
        simp only [h, h0, ↓reduceIte])]
  rw [Fintype.sum_prod_type]
  have hinner : ∀ k : Fin (2 ^ m + 1),
      (∑ p : (Fin out.rank → ZMod 2) × (Fin m → ZMod 2),
        if p.1 = 0 then
          (postSelectMubStep out.rank out.rank_le W).run ψ hψ
            (k, joinBits out.rank out.rank_le 0 p.2)
        else 0) =
      ∑ b : Fin m → ZMod 2,
        ENNReal.ofReal (1 - stateGroupDist ψ out.toStabilizerCode ^ 2) *
          mubSamplePMF m (decodedSuffixState out ψ) (norm_decodedSuffixState out ψ) (k, b) := by
    intro k
    rw [Fintype.sum_prod_type, Finset.sum_eq_single (0 : Fin out.rank → ZMod 2)]
    · refine Finset.sum_congr rfl fun b _ ↦ ?_
      simp only [↓reduceIte]
      exact postSelectMubStep_run_prefixZero out hψ hdist k b
    · intro a _ ha
      exact Finset.sum_eq_zero fun b _ ↦ by simp [ha]
    · intro h; exact (h (Finset.mem_univ _)).elim
  simp_rw [hinner, ← Finset.mul_sum]
  rw [← Fintype.sum_prod_type']
  have htsum : (∑ ω : Fin (2 ^ m + 1) × (Fin m → ZMod 2),
      mubSamplePMF m (decodedSuffixState out ψ) (norm_decodedSuffixState out ψ) ω) = 1 := by
    have h1 := (mubSamplePMF m (decodedSuffixState out ψ) (norm_decodedSuffixState out ψ)).tsum_coe
    rwa [tsum_fintype] at h1
  rw [htsum, mul_one]

/-- Ordered list of indices `i : Fin N` where `mask i = true`. -/
def passIndices {N : ℕ} (mask : Fin N → Bool) : List (Fin N) :=
  (List.finRange N).filter fun i ↦ mask i

private lemma passIndices_nodup {N : ℕ} (mask : Fin N → Bool) :
    (passIndices mask).Nodup :=
  (List.nodup_finRange N).filter _

private lemma passIndices_mem_true {N : ℕ} (mask : Fin N → Bool) {i : Fin N}
    (hi : i ∈ passIndices mask) : mask i = true := by
  simp only [passIndices, List.mem_filter] at hi
  exact hi.2

private lemma passIndices_length_eq_card {N : ℕ} (mask : Fin N → Bool) :
    (passIndices mask).length = (Finset.univ.filter fun i : Fin N ↦ mask i = true).card := by
  have h1 : (passIndices mask).toFinset = Finset.univ.filter fun i : Fin N ↦ mask i = true := by
    ext i
    simp [passIndices]
  rw [← h1, List.toFinset_card_of_nodup (passIndices_nodup mask)]

/-- Extract the first `M` passing `(k, suffixBits y)` samples from `N` raw post-selection runs,
returning `none` if fewer than `M` runs produced an all-zero `r`-qubit prefix. -/
def extractPassing {n : ℕ} (r : ℕ) (hr : r ≤ n) (N M : ℕ)
    (raw : Fin N → Fin (2 ^ (n - r) + 1) × (Fin n → ZMod 2)) :
    Option (Fin M → Fin (2 ^ (n - r) + 1) × (Fin (n - r) → ZMod 2)) :=
  let mask : Fin N → Bool := fun i ↦ decide (prefixZero r hr (raw i).2)
  let idxs := passIndices mask
  if hM : M ≤ idxs.length then
    some fun j : Fin M ↦
      let i := idxs[j.1]'(by omega)
      ((raw i).1, suffixBits r hr (raw i).2)
  else
    none

private lemma extractPassing_eq_none_iff {n : ℕ} (r : ℕ) (hr : r ≤ n) (N M : ℕ)
    (raw : Fin N → Fin (2 ^ (n - r) + 1) × (Fin n → ZMod 2)) :
    extractPassing r hr N M raw = none ↔
      (Finset.univ.filter fun i : Fin N ↦ prefixZero r hr (raw i).2).card < M := by
  dsimp only [extractPassing]
  have hlen : (passIndices fun i ↦ decide (prefixZero r hr (raw i).2)).length =
      (Finset.univ.filter fun i : Fin N ↦ prefixZero r hr (raw i).2).card := by
    rw [passIndices_length_eq_card]
    refine congrArg Finset.card (Finset.ext fun i ↦ ?_)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq]
  split_ifs with hM
  · simp only [false_iff, not_lt]; omega
  · simp only [true_iff]; omega

/-- Exact i.i.d. marginalization bound for prefix-zero post-selection:
for any bad event `BadSub` on `M`-tuples of `(n - r)`-qubit MUB samples, the probability that `N`
independent runs of `postSelectMubStep` yield `≥ M` passing copies whose first `M` passing
samples land in `BadSub` is at most the `M`-fold i.i.d. probability of `BadSub` under
`mubSamplePMF (n - r) φ`. -/
theorem postSelect_extract_bad_le {n : ℕ} (out : StabilizerGeneratorOutput n)
    {ψ : QubitHilbert (Fin n)} (hψ : ‖ψ‖ = 1)
    (hdist : stateGroupDist ψ out.toStabilizerCode < 1) (N M : ℕ)
    (BadSub : Set (Fin M → Fin (2 ^ (n - out.rank) + 1) × (Fin (n - out.rank) → ZMod 2))) :
    let W := (decodingCircuitOfGenerators out.rank_le out.gens).val
    let pRaw := (SingleCopyAlgo.replicate N (postSelectMubStep out.rank out.rank_le W)).run ψ hψ
    let pSub := Cslib.Probability.PMF.pi (fun _ : Fin M ↦
      mubSamplePMF (n - out.rank) (decodedSuffixState out ψ) (norm_decodedSuffixState out ψ))
    pRaw.toOuterMeasure
        {raw | ∃ f, extractPassing out.rank out.rank_le N M raw = some f ∧ f ∈ BadSub} ≤
      pSub.toOuterMeasure BadSub := by
  classical
  dsimp only
  let W := (decodingCircuitOfGenerators out.rank_le out.gens).val
  let pRaw := (SingleCopyAlgo.replicate N (postSelectMubStep out.rank out.rank_le W)).run ψ hψ
  let m := n - out.rank
  let q := (postSelectMubStep out.rank out.rank_le W).run ψ hψ
  let qSub := mubSamplePMF m (decodedSuffixState out ψ) (norm_decodedSuffixState out ψ)
  let pSub := Cslib.Probability.PMF.pi (fun _ : Fin M ↦ qSub)
  let p0 : ENNReal := ENNReal.ofReal (1 - stateGroupDist ψ out.toStabilizerCode ^ 2)
  have hraw_prod : ∀ raw, pRaw raw = ∏ i : Fin N, q (raw i) :=
    run_replicate_apply N (postSelectMubStep out.rank out.rank_le W) ψ hψ
  have hq_pass : ∀ ω : Fin (2 ^ m + 1) × (Fin n → ZMod 2), prefixZero out.rank out.rank_le ω.2 →
      q ω = p0 * qSub (ω.1, suffixBits out.rank out.rank_le ω.2) := by
    intro ω hω
    have hjoin : joinBits out.rank out.rank_le 0 (suffixBits out.rank out.rank_le ω.2) = ω.2 :=
      joinBits_zero_suffix_of_prefixZero out.rank out.rank_le hω
    have h1 :=
      postSelectMubStep_run_prefixZero out hψ hdist ω.1 (suffixBits out.rank out.rank_le ω.2)
    simpa [q, qSub, p0, hjoin] using h1
  have hsum_pass : (∑ ω : Fin (2 ^ m + 1) × (Fin n → ZMod 2),
      if prefixZero out.rank out.rank_le ω.2 then q ω else 0) = p0 :=
    postSelectMubStep_prefixZero_prob out hψ hdist
  have hsum_all : (∑ ω : Fin (2 ^ m + 1) × (Fin n → ZMod 2), q ω) = 1 := by
    have h1 := q.tsum_coe
    rwa [tsum_fintype] at h1
  let pFail : ENNReal := ∑ ω : Fin (2 ^ m + 1) × (Fin n → ZMod 2),
    if prefixZero out.rank out.rank_le ω.2 then 0 else q ω
  have hp0_add_fail : p0 + pFail = 1 := by
    rw [← hsum_pass]
    dsimp only [pFail]
    rw [← Finset.sum_add_distrib]
    refine (Finset.sum_congr rfl fun ω _ ↦ ?_).trans hsum_all
    split_ifs <;> simp
  let E : Set (Fin N → Fin (2 ^ m + 1) × (Fin n → ZMod 2)) :=
    {raw | ∃ f, extractPassing out.rank out.rank_le N M raw = some f ∧ f ∈ BadSub}
  let maskOf : (Fin N → Fin (2 ^ m + 1) × (Fin n → ZMod 2)) → (Fin N → Bool) :=
    fun raw i ↦ decide (prefixZero out.rank out.rank_le (raw i).2)
  change pRaw.toOuterMeasure E ≤ pSub.toOuterMeasure BadSub
  rw [PMF.toOuterMeasure_apply, tsum_fintype]
  rw [← Finset.sum_fiberwise_of_maps_to (g := maskOf) (t := Finset.univ)
    (fun _ _ ↦ Finset.mem_univ _)]
  have hfiber : ∀ mask : Fin N → Bool,
      (∑ raw ∈ Finset.univ.filter (fun raw ↦ maskOf raw = mask), E.indicator (⇑pRaw) raw) ≤
        (∏ i : Fin N, if mask i then p0 else pFail) * pSub.toOuterMeasure BadSub := by
    intro mask
    by_cases hM : M ≤ (passIndices mask).length
    · let idx : Fin M → Fin N := fun j ↦ (passIndices mask)[j.1]'(by omega)
      have hidx_inj : Function.Injective idx := by
        intro j₁ j₂ heq
        have hnodup := passIndices_nodup mask
        have hval := (List.Nodup.getElem_inj_iff hnodup).mp heq
        exact Fin.ext hval
      have hidx_true : ∀ j : Fin M, mask (idx j) = true := fun j ↦
        passIndices_mem_true mask (List.getElem_mem _)
      let eIdx : Fin M ⊕ {i : Fin N // i ∉ Set.range idx} ≃ Fin N :=
        { toFun := Sum.elim idx Subtype.val
          invFun := fun i ↦
            if h : i ∈ Set.range idx then Sum.inl h.choose else Sum.inr ⟨i, h⟩
          left_inv := fun s ↦ by
            cases s with
            | inl j =>
                have hj : idx j ∈ Set.range idx := ⟨j, rfl⟩
                simp only [Sum.elim_inl, hj, ↓reduceDIte]
                exact congrArg Sum.inl (hidx_inj hj.choose_spec)
            | inr i =>
                simp only [Sum.elim_inr, i.2, ↓reduceDIte]
          right_inv := fun i ↦ by
            by_cases hi : i ∈ Set.range idx
            · simp only [hi, ↓reduceDIte, Sum.elim_inl, hi.choose_spec]
            · simp only [hi, ↓reduceDIte, Sum.elim_inr] }
      let Ω := Fin (2 ^ m + 1) × (Fin n → ZMod 2)
      let ΩSub := Fin (2 ^ m + 1) × (Fin m → ZMod 2)
      let eRaw : (Fin N → Ω) ≃ (Fin M → Ω) × ({i : Fin N // i ∉ Set.range idx} → Ω) :=
        (Equiv.arrowCongr eIdx.symm (Equiv.refl Ω)).trans (Equiv.sumArrowEquivProdArrow _ _ _)
      have heRaw_fst : ∀ (raw : Fin N → Ω) (j : Fin M), (eRaw raw).1 j = raw (idx j) := by
        intro raw j
        dsimp only [eRaw, Equiv.trans_apply, Equiv.arrowCongr_apply, Equiv.symm_symm,
          Equiv.refl_apply, Equiv.sumArrowEquivProdArrow_apply_fst]
        simp [eIdx]
      have heRaw_snd : ∀ (raw : Fin N → Ω) (r' : {i : Fin N // i ∉ Set.range idx}),
          (eRaw raw).2 r' = raw r'.1 := by
        intro raw r'
        dsimp only [eRaw, Equiv.trans_apply, Equiv.arrowCongr_apply, Equiv.symm_symm,
          Equiv.refl_apply, Equiv.sumArrowEquivProdArrow_apply_snd]
        simp [eIdx]
      have hraw_u : ∀ (u : Fin M → Ω) (v : {i : Fin N // i ∉ Set.range idx} → Ω) (j : Fin M),
          eRaw.symm (u, v) (idx j) = u j := fun u v j ↦ by
        have h := heRaw_fst (eRaw.symm (u, v)) j
        simpa using h.symm
      have hraw_v : ∀ (u : Fin M → Ω) (v : {i : Fin N // i ∉ Set.range idx} → Ω)
          (r' : {i : Fin N // i ∉ Set.range idx}),
          eRaw.symm (u, v) r'.1 = v r' := fun u v r' ↦ by
        have h := heRaw_snd (eRaw.symm (u, v)) r'
        simpa using h.symm
      have hsum_eq :
          (∑ raw ∈ Finset.univ.filter (fun raw ↦ maskOf raw = mask), E.indicator (⇑pRaw) raw) =
          ∑ raw : Fin N → Ω,
            if maskOf raw = mask ∧ raw ∈ E then ∏ i : Fin N, q (raw i) else 0 := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun raw _ ↦ ?_
        by_cases hm : maskOf raw = mask
        · by_cases hE : raw ∈ E
          · simp only [hm, hE, and_self, ↓reduceIte, Set.indicator_of_mem, hraw_prod]
          · rw [Set.indicator_of_notMem hE]
            simp only [hm, hE, and_false, ↓reduceIte]
        · simp only [hm, false_and, ↓reduceIte]
      rw [hsum_eq]
      have hcond_split : ∀ (u : Fin M → Ω) (v : {i : Fin N // i ∉ Set.range idx} → Ω),
          (maskOf (eRaw.symm (u, v)) = mask ∧ eRaw.symm (u, v) ∈ E) ↔
            ((∀ j : Fin M, prefixZero out.rank out.rank_le (u j).2) ∧
              (fun j : Fin M ↦ ((u j).1, suffixBits out.rank out.rank_le (u j).2)) ∈ BadSub) ∧
            (∀ r' : {i : Fin N // i ∉ Set.range idx},
              decide (prefixZero out.rank out.rank_le (v r').2) = mask r'.1) := by
        intro u v
        constructor
        · rintro ⟨hmask, ⟨f, hf_eq, hf_bad⟩⟩
          have hu_pre : ∀ j : Fin M, prefixZero out.rank out.rank_le (u j).2 := fun j ↦ by
            have hmj := congrFun hmask (idx j)
            rw [hidx_true j] at hmj
            simpa [maskOf, hraw_u u v j] using hmj
          have hv_mask : ∀ r' : {i : Fin N // i ∉ Set.range idx},
              decide (prefixZero out.rank out.rank_le (v r').2) = mask r'.1 := fun r' ↦ by
            have hmr := congrFun hmask r'.1
            simpa [maskOf, hraw_v u v r'] using hmr
          have hf_val : f = fun j : Fin M ↦ ((u j).1, suffixBits out.rank out.rank_le (u j).2) := by
            dsimp only [extractPassing] at hf_eq
            have hmask' : (fun i ↦ decide (prefixZero out.rank out.rank_le
                (eRaw.symm (u, v) i).2)) = mask := hmask
            simp only [hmask', hM, ↓reduceDIte, Option.some.injEq] at hf_eq
            rw [← hf_eq]
            funext j
            dsimp only [idx]
            rw [hraw_u u v j]
          exact ⟨⟨hu_pre, hf_val ▸ hf_bad⟩, hv_mask⟩
        · rintro ⟨⟨hu_pre, hu_bad⟩, hv_mask⟩
          have hmask : maskOf (eRaw.symm (u, v)) = mask := by
            funext i
            by_cases hi : i ∈ Set.range idx
            · rcases hi with ⟨j, rfl⟩
              simp [maskOf, hraw_u u v j, hu_pre j, hidx_true j]
            · simpa [maskOf, hraw_v u v ⟨i, hi⟩] using hv_mask ⟨i, hi⟩
          refine ⟨hmask, fun j ↦ ((u j).1, suffixBits out.rank out.rank_le (u j).2), ?_, hu_bad⟩
          dsimp only [extractPassing]
          have hmask' : (fun i ↦ decide (prefixZero out.rank out.rank_le
              (eRaw.symm (u, v) i).2)) = mask := hmask
          simp only [hmask', hM, ↓reduceDIte, Option.some.injEq]
          funext j
          dsimp only [idx]
          rw [hraw_u u v j]
      have hprod_split : ∀ (u : Fin M → Ω) (v : {i : Fin N // i ∉ Set.range idx} → Ω),
          (∏ i : Fin N, q (eRaw.symm (u, v) i)) =
            (∏ j : Fin M, q (u j)) * (∏ r' : {i : Fin N // i ∉ Set.range idx}, q (v r')) := by
        intro u v
        rw [← Fintype.prod_equiv eIdx (fun s ↦ q (eRaw.symm (u, v) (eIdx s)))
          (fun i ↦ q (eRaw.symm (u, v) i)) (fun _ ↦ rfl), Fintype.prod_sum_type]
        congr 1
        · refine Finset.prod_congr rfl fun j _ ↦ ?_
          simp [eIdx, hraw_u u v j]
        · refine Finset.prod_congr rfl fun r' _ ↦ ?_
          simp [eIdx, hraw_v u v r']
      rw [Fintype.sum_equiv eRaw _ (fun p ↦
        (if (∀ j : Fin M, prefixZero out.rank out.rank_le (p.1 j).2) ∧
            (fun j : Fin M ↦ ((p.1 j).1, suffixBits out.rank out.rank_le (p.1 j).2)) ∈ BadSub then
          ∏ j : Fin M, q (p.1 j) else 0) *
        (if ∀ r' : {i : Fin N // i ∉ Set.range idx},
            decide (prefixZero out.rank out.rank_le (p.2 r').2) = mask r'.1 then
          ∏ r' : {i : Fin N // i ∉ Set.range idx}, q (p.2 r') else 0)) (fun raw ↦ by
            have hsymm : eRaw.symm (eRaw raw) = raw := eRaw.left_inv raw
            have hc := hcond_split (eRaw raw).1 (eRaw raw).2
            have hp := hprod_split (eRaw raw).1 (eRaw raw).2
            rw [hsymm] at hc hp
            split_ifs <;> simp_all)]
      rw [Fintype.sum_prod_type]
      have hfactor :
          (∑ u : Fin M → Ω, ∑ v : {i : Fin N // i ∉ Set.range idx} → Ω,
            (if (∀ j : Fin M, prefixZero out.rank out.rank_le (u j).2) ∧
                (fun j : Fin M ↦ ((u j).1, suffixBits out.rank out.rank_le (u j).2)) ∈ BadSub then
              ∏ j : Fin M, q (u j) else 0) *
            (if ∀ r' : {i : Fin N // i ∉ Set.range idx},
                decide (prefixZero out.rank out.rank_le (v r').2) = mask r'.1 then
              ∏ r' : {i : Fin N // i ∉ Set.range idx}, q (v r') else 0)) =
          (∑ u : Fin M → Ω,
            if (∀ j : Fin M, prefixZero out.rank out.rank_le (u j).2) ∧
                (fun j : Fin M ↦ ((u j).1, suffixBits out.rank out.rank_le (u j).2)) ∈ BadSub then
              ∏ j : Fin M, q (u j) else 0) *
          (∑ v : {i : Fin N // i ∉ Set.range idx} → Ω,
            if ∀ r' : {i : Fin N // i ∉ Set.range idx},
                decide (prefixZero out.rank out.rank_le (v r').2) = mask r'.1 then
              ∏ r' : {i : Fin N // i ∉ Set.range idx}, q (v r') else 0) := by
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun u _ ↦ (Finset.mul_sum _ _ _).symm
      rw [hfactor]
      have hu_eval :
          (∑ u : Fin M → Ω,
            if (∀ j : Fin M, prefixZero out.rank out.rank_le (u j).2) ∧
                (fun j : Fin M ↦ ((u j).1, suffixBits out.rank out.rank_le (u j).2)) ∈ BadSub then
              ∏ j : Fin M, q (u j) else 0) =
          (∏ _ : Fin M, p0) * pSub.toOuterMeasure BadSub := by
        let eΩ : Ω ≃ (Fin out.rank → ZMod 2) × ΩSub :=
          { toFun := fun ω ↦ (fun i ↦ ω.2 (Fin.castLE out.rank_le i),
              (ω.1, suffixBits out.rank out.rank_le ω.2))
            invFun := fun p ↦ (p.2.1, joinBits out.rank out.rank_le p.1 p.2.2)
            left_inv := fun ω ↦ Prod.ext rfl ((splitBitsEquiv out.rank out.rank_le).left_inv ω.2)
            right_inv := fun ⟨a, k, b⟩ ↦ by
              simp only [joinBits_prefix, suffixBits_joinBits] }
        let eU : (Fin M → Ω) ≃ (Fin M → Fin out.rank → ZMod 2) × (Fin M → ΩSub) :=
          (Equiv.arrowCongr (Equiv.refl (Fin M)) eΩ).trans (Equiv.arrowProdEquivProdArrow _ _ _)
        rw [Fintype.sum_equiv eU _ (fun p ↦
          if p.1 = 0 ∧ p.2 ∈ BadSub then
            ∏ j : Fin M, p0 * qSub (p.2 j)
          else 0) (fun u ↦ by
            have h1 : (∀ j : Fin M, prefixZero out.rank out.rank_le (u j).2) ↔ (eU u).1 = 0 := by
              simp [eU, eΩ, prefixZero, funext_iff]
            have h2 : (fun j : Fin M ↦ ((u j).1, suffixBits out.rank out.rank_le (u j).2)) =
                (eU u).2 := rfl
            split_ifs with hL hR₁ hR₂
            · refine Finset.prod_congr rfl fun j _ ↦ ?_
              exact hq_pass (u j) (hL.1 j)
            · exact (hR₁ ⟨h1.mp hL.1, h2 ▸ hL.2⟩).elim
            · exact (hL ⟨h1.mpr hR₂.1, h2.symm ▸ hR₂.2⟩).elim
            · rfl)]
        rw [Fintype.sum_prod_type, Finset.sum_eq_single (0 : Fin M → Fin out.rank → ZMod 2)]
        · simp only [true_and, Finset.prod_mul_distrib]
          rw [PMF.toOuterMeasure_apply, tsum_fintype, Finset.mul_sum]
          refine Finset.sum_congr rfl fun f _ ↦ ?_
          by_cases hf : f ∈ BadSub
          · rw [Set.indicator_of_mem hf]
            simp only [hf, ↓reduceIte, pSub, Cslib.Probability.PMF.pi_apply]
          · rw [Set.indicator_of_notMem hf]
            simp only [hf, ↓reduceIte, mul_zero]
        · intro a _ ha
          exact Finset.sum_eq_zero fun f _ ↦ by simp [ha]
        · intro h; exact (h (Finset.mem_univ _)).elim
      have hv_eval :
          (∑ v : {i : Fin N // i ∉ Set.range idx} → Ω,
            if ∀ r' : {i : Fin N // i ∉ Set.range idx},
                decide (prefixZero out.rank out.rank_le (v r').2) = mask r'.1 then
              ∏ r' : {i : Fin N // i ∉ Set.range idx}, q (v r') else 0) =
          ∏ r' : {i : Fin N // i ∉ Set.range idx}, if mask r'.1 then p0 else pFail := by
        have hrew : ∀ v : {i : Fin N // i ∉ Set.range idx} → Ω,
            (if ∀ r' : {i : Fin N // i ∉ Set.range idx},
                decide (prefixZero out.rank out.rank_le (v r').2) = mask r'.1 then
              ∏ r' : {i : Fin N // i ∉ Set.range idx}, q (v r') else 0) =
            ∏ r' : {i : Fin N // i ∉ Set.range idx},
              if decide (prefixZero out.rank out.rank_le (v r').2) = mask r'.1 then
                q (v r') else 0 := fun v ↦ by
          split_ifs with hv
          · exact Finset.prod_congr rfl fun r' _ ↦ by simp [hv r']
          · push Not at hv
            rcases hv with ⟨r₀, hr₀⟩
            exact (Finset.prod_eq_zero (Finset.mem_univ r₀) (by simp [hr₀])).symm
        simp_rw [hrew]
        rw [← Fintype.prod_sum (fun (r' : {i : Fin N // i ∉ Set.range idx}) (ω : Ω) ↦
          if decide (prefixZero out.rank out.rank_le ω.2) = mask r'.1 then q ω else 0)]
        refine Finset.prod_congr rfl fun r' _ ↦ ?_
        cases hm : mask r'.1
        · dsimp only [pFail]
          refine Finset.sum_congr rfl fun ω _ ↦ ?_
          by_cases hpre : prefixZero out.rank out.rank_le ω.2 <;> simp [hpre]
        · rw [← hsum_pass]
          refine Finset.sum_congr rfl fun ω _ ↦ ?_
          by_cases hpre : prefixZero out.rank out.rank_le ω.2 <;> simp [hpre]
      rw [hu_eval, hv_eval]
      have hmask_prod :
          (∏ i : Fin N, if mask i then p0 else pFail) =
            (∏ _ : Fin M, p0) *
              (∏ r' : {i : Fin N // i ∉ Set.range idx}, if mask r'.1 then p0 else pFail) := by
        rw [← Fintype.prod_equiv eIdx (fun s ↦ if mask (eIdx s) then p0 else pFail)
          (fun i ↦ if mask i then p0 else pFail) (fun _ ↦ rfl), Fintype.prod_sum_type]
        congr 1
        refine Finset.prod_congr rfl fun j _ ↦ by simp [eIdx, hidx_true j]
      rw [hmask_prod]
      ring_nf; exact le_rfl
    · have hzero :
          (∑ raw ∈ Finset.univ.filter (fun raw ↦ maskOf raw = mask), E.indicator (⇑pRaw) raw) =
            0 := by
        refine Finset.sum_eq_zero fun raw hraw ↦ ?_
        have hmask : maskOf raw = mask := (Finset.mem_filter.mp hraw).2
        have hnotE : raw ∉ E := by
          rintro ⟨f, hf_eq, _⟩
          dsimp only [extractPassing] at hf_eq
          have hmask' : (fun i ↦ decide (prefixZero out.rank out.rank_le (raw i).2)) = mask :=
            hmask
          simp [hmask', hM] at hf_eq
        exact Set.indicator_of_notMem hnotE _
      rw [hzero]; exact bot_le
  calc (∑ mask : Fin N → Bool,
          ∑ raw ∈ Finset.univ.filter (fun raw ↦ maskOf raw = mask), E.indicator (⇑pRaw) raw)
      ≤ ∑ mask : Fin N → Bool,
          (∏ i : Fin N, if mask i then p0 else pFail) * pSub.toOuterMeasure BadSub :=
        Finset.sum_le_sum fun mask _ ↦ hfiber mask
    _ = (∑ mask : Fin N → Bool, ∏ i : Fin N, if mask i then p0 else pFail) *
          pSub.toOuterMeasure BadSub := (Finset.sum_mul _ _ _).symm
    _ = (∏ _ : Fin N, (p0 + pFail)) * pSub.toOuterMeasure BadSub := by
        congr 1
        rw [← Fintype.prod_sum (fun (_ : Fin N) (b : Bool) ↦ if b then p0 else pFail)]
        refine Finset.prod_congr rfl fun _ _ ↦ ?_
        rw [Fintype.sum_bool]
        simp
    _ = pSub.toOuterMeasure BadSub := by rw [hp0_add_fail, Finset.prod_const_one, one_mul]

/-- Multiplicative Chernoff bound (`CslibFrontier.Probability.Chernoff`):
when `D(ψ, S) ≤ 1 / 4`, running `2 * M` independent copies of `postSelectMubStep` yields fewer than
`M` passing prefix-zero outcomes with probability at most `exp(-M / 5)`. -/
theorem postSelect_tooFew_le {n : ℕ} (out : StabilizerGeneratorOutput n)
    {ψ : QubitHilbert (Fin n)} (hψ : ‖ψ‖ = 1)
    (hdist : stateGroupDist ψ out.toStabilizerCode ≤ 1 / 4) (M : ℕ) :
    let W := (decodingCircuitOfGenerators out.rank_le out.gens).val
    let pRaw := (SingleCopyAlgo.replicate (2 * M)
      (postSelectMubStep out.rank out.rank_le W)).run ψ hψ
    pRaw.toOuterMeasure
        {raw | extractPassing out.rank out.rank_le (2 * M) M raw = none} ≤
      ENNReal.ofReal (Real.exp (-(M : ℝ) / 5)) := by
  dsimp only
  let W := (decodingCircuitOfGenerators out.rank_le out.gens).val
  let pRaw := (SingleCopyAlgo.replicate (2 * M)
    (postSelectMubStep out.rank out.rank_le W)).run ψ hψ
  let m := n - out.rank
  let q := (postSelectMubStep out.rank out.rank_le W).run ψ hψ
  let pPi := Cslib.Probability.PMF.pi (fun _ : Fin (2 * M) ↦ q)
  have hp_eq : pRaw = pPi := by
    ext raw
    rw [Cslib.Probability.PMF.pi_apply]
    exact run_replicate_apply (2 * M) (postSelectMubStep out.rank out.rank_le W) ψ hψ raw
  change pRaw.toOuterMeasure _ ≤ _
  rw [hp_eq]
  have hdist_lt1 : stateGroupDist ψ out.toStabilizerCode < 1 := by linarith
  have hd_nn : 0 ≤ stateGroupDist ψ out.toStabilizerCode := by
    rw [stateGroupDist_eq_sqrt_one_sub_proj hψ]; exact Real.sqrt_nonneg _
  have hp0_ge : (15 / 16 : ℝ) ≤ 1 - stateGroupDist ψ out.toStabilizerCode ^ 2 := by nlinarith
  let score : Fin (2 * M) → Fin (2 ^ m + 1) × (Fin n → ZMod 2) → ℝ :=
    fun _ ω ↦ if prefixZero out.rank out.rank_le ω.2 then 1 else 0
  have hscore_Icc : ∀ (i : Fin (2 * M)) (ω : Fin (2 ^ m + 1) × (Fin n → ZMod 2)),
      ω ∈ q.support → score i ω ∈ Set.Icc (0 : ℝ) 1 := fun _ ω _ ↦ by
    dsimp only [score]; split_ifs <;> norm_num
  let μ : ℝ := (2 * M : ℝ) * (15 / 16)
  have hμ_le : μ ≤ ∑ i : Fin (2 * M),
      ∑ ω : Fin (2 ^ m + 1) × (Fin n → ZMod 2), (q ω).toReal * score i ω := by
    have hconst : ∀ i : Fin (2 * M),
        (∑ ω : Fin (2 ^ m + 1) × (Fin n → ZMod 2), (q ω).toReal * score i ω) =
          1 - stateGroupDist ψ out.toStabilizerCode ^ 2 := by
      intro i
      have hsum_enn : (∑ ω : Fin (2 ^ m + 1) × (Fin n → ZMod 2),
          if prefixZero out.rank out.rank_le ω.2 then q ω else 0) =
          ENNReal.ofReal (1 - stateGroupDist ψ out.toStabilizerCode ^ 2) :=
        postSelectMubStep_prefixZero_prob out hψ hdist_lt1
      have htoReal := congrArg ENNReal.toReal hsum_enn
      rw [ENNReal.toReal_ofReal (by linarith),
        ENNReal.toReal_sum fun ω _ ↦ by
          split_ifs
          · exact q.apply_ne_top ω
          · exact ENNReal.zero_ne_top] at htoReal
      rw [← htoReal]
      refine Finset.sum_congr rfl fun ω _ ↦ ?_
      dsimp only [score]; split_ifs <;> simp
    simp_rw [hconst]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    dsimp only [μ]
    nlinarith [Nat.cast_nonneg (α := ℝ) M]
  let δc : ℝ := 7 / 15
  have hsub : {raw : Fin (2 * M) → Fin (2 ^ m + 1) × (Fin n → ZMod 2) |
      extractPassing out.rank out.rank_le (2 * M) M raw = none} ⊆
      {raw | ∑ i : Fin (2 * M), score i (raw i) ≤ (1 - δc) * μ} := by
    intro raw hraw
    have hlt := (extractPassing_eq_none_iff out.rank out.rank_le (2 * M) M raw).mp hraw
    have hsum_card : (∑ i : Fin (2 * M), score i (raw i)) =
        ((Finset.univ.filter fun i : Fin (2 * M) ↦
          prefixZero out.rank out.rank_le (raw i).2).card : ℝ) := by
      simp only [score, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    have hlt_r : ((Finset.univ.filter fun i : Fin (2 * M) ↦
        prefixZero out.rank out.rank_le (raw i).2).card : ℝ) ≤ (M : ℝ) :=
      Nat.cast_le.mpr hlt.le
    have hmu_eq : (1 - δc) * μ = (M : ℝ) := by dsimp only [δc, μ]; ring
    change ∑ i : Fin (2 * M), score i (raw i) ≤ (1 - δc) * μ
    rw [hsum_card, hmu_eq]
    exact hlt_r
  have hch := Cslib.Probability.PMF.pi_sum_le_one_sub_mul (p := fun _ : Fin (2 * M) ↦ q)
    score hscore_Icc hμ_le (show (0 : ℝ) ≤ δc by dsimp only [δc]; norm_num)
  have hexp_le : Real.exp (-(δc ^ 2 * μ / 2)) ≤ Real.exp (-(M : ℝ) / 5) := by
    apply Real.exp_le_exp.mpr
    dsimp only [δc, μ]
    have hM_nn : (0 : ℝ) ≤ M := Nat.cast_nonneg M
    linarith
  have hle_real : (pPi.toOuterMeasure
      {raw | extractPassing out.rank out.rank_le (2 * M) M raw = none}).toReal ≤
      Real.exp (-(M : ℝ) / 5) :=
    (ENNReal.toReal_mono
      (ne_top_of_le_ne_top ENNReal.one_ne_top (pmf_toOuterMeasure_le_one pPi _))
      (pPi.toOuterMeasure.mono hsub)).trans (hch.trans hexp_le)
  have hfin : pPi.toOuterMeasure
      {raw | extractPassing out.rank out.rank_le (2 * M) M raw = none} ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top (pmf_toOuterMeasure_le_one pPi _)
  rw [← ENNReal.ofReal_toReal hfin]
  exact ENNReal.ofReal_le_ofReal hle_real

/-- Combined post-selected MUB shadow concentration + Chernoff bound:
given `D(ψ, S) ≤ 1 / 4`, `1 ≤ n - out.rank`, `0 < ε ≤ 1`, and `M` satisfying
`tomographySamples (n - out.rank) ε δ ≤ M`, running `2 * M` single-copy `postSelectMubStep`
measurements fails to produce a good MUB shadow (operator-norm error `≤ ε²/16` around
`decodedSuffixState out ψ`) with probability at most `exp(-M / 5) + δ / 2`. -/
theorem postSelect_mubShadow_bad_le {n : ℕ} (out : StabilizerGeneratorOutput n)
    (hm : 1 ≤ n - out.rank) {ψ : QubitHilbert (Fin n)} (hψ : ‖ψ‖ = 1)
    (hdist : stateGroupDist ψ out.toStabilizerCode ≤ 1 / 4)
    {ε δ : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hδ0 : 0 < δ)
    {M : ℕ} (hM_ge : tomographySamples (n - out.rank) ε δ ≤ M) :
    let W := (decodingCircuitOfGenerators out.rank_le out.gens).val
    let pRaw := (SingleCopyAlgo.replicate (2 * M)
      (postSelectMubStep out.rank out.rank_le W)).run ψ hψ
    let φ := decodedSuffixState out ψ
    pRaw.toOuterMeasure {raw |
      match extractPassing out.rank out.rank_le (2 * M) M raw with
      | none => True
      | some f => ¬ ∀ x : QubitHilbert (Fin (n - out.rank)),
          ‖(mubEmpiricalShadow (n - out.rank) M f - Cslib.Quantum.pureState φ).toEuclideanLin x‖ ≤
            (ε ^ 2 / 16) * ‖x‖} ≤
      ENNReal.ofReal (Real.exp (-(M : ℝ) / 5)) + ENNReal.ofReal (δ / 2) := by
  dsimp only
  let W := (decodingCircuitOfGenerators out.rank_le out.gens).val
  let pRaw := (SingleCopyAlgo.replicate (2 * M)
    (postSelectMubStep out.rank out.rank_le W)).run ψ hψ
  let φ := decodedSuffixState out ψ
  let m := n - out.rank
  let BadSub : Set (Fin M → Fin (2 ^ m + 1) × (Fin m → ZMod 2)) :=
    {f | ¬ ∀ x : QubitHilbert (Fin m),
      ‖(mubEmpiricalShadow m M f - Cslib.Quantum.pureState φ).toEuclideanLin x‖ ≤
        (ε ^ 2 / 16) * ‖x‖}
  have hsub_union :
      {raw : Fin (2 * M) → Fin (2 ^ m + 1) × (Fin n → ZMod 2) |
        match extractPassing out.rank out.rank_le (2 * M) M raw with
        | none => True
        | some f => f ∈ BadSub} ⊆
      {raw | extractPassing out.rank out.rank_le (2 * M) M raw = none} ∪
      {raw | ∃ f, extractPassing out.rank out.rank_le (2 * M) M raw = some f ∧ f ∈ BadSub} := by
    intro raw hraw
    change (match extractPassing out.rank out.rank_le (2 * M) M raw with
      | none => True | some f => f ∈ BadSub) at hraw
    cases h : extractPassing out.rank out.rank_le (2 * M) M raw with
    | none => exact Or.inl h
    | some f =>
        rw [h] at hraw
        exact Or.inr ⟨f, h, hraw⟩
  have h1 := (pRaw.toOuterMeasure.mono hsub_union).trans
    (MeasureTheory.measure_union_le (μ := pRaw.toOuterMeasure) _ _)
  have htooFew := postSelect_tooFew_le out hψ hdist M
  have hdist_lt1 : stateGroupDist ψ out.toStabilizerCode < 1 := by linarith
  have hextract := postSelect_extract_bad_le out hψ hdist_lt1 (2 * M) M BadSub
  let pSub := Cslib.Probability.PMF.pi (fun _ : Fin M ↦
    mubSamplePMF m φ (norm_decodedSuffixState out ψ))
  have hsub_conc : pSub.toOuterMeasure BadSub ≤ ENNReal.ofReal (δ / 2) := by
    have hM_pos : 0 < M := lt_of_lt_of_le (tomographySamples_pos m ε δ) hM_ge
    have hη0 : 0 < ε ^ 2 / 16 := by positivity
    have hsubF : BadSub ⊆ {f | ∃ x : QubitHilbert (Fin m), ‖x‖ = 1 ∧
        ε ^ 2 / 16 ≤
          ‖(mubEmpiricalShadow m M f - Cslib.Quantum.pureState φ).toEuclideanLin x‖} := by
      intro f hf
      change ¬ (∀ x, _) at hf
      push Not at hf
      rcases hf with ⟨x, hx⟩
      have hx0 : x ≠ 0 := by intro h0; subst h0; simp at hx
      have hnx : 0 < ‖x‖ := norm_pos_iff.mpr hx0
      refine ⟨((‖x‖⁻¹ : ℝ) : ℂ) • x, ?_, ?_⟩
      · rw [norm_smul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (inv_nonneg.mpr hnx.le), inv_mul_cancel₀ hnx.ne']
      · rw [map_smul, norm_smul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (inv_nonneg.mpr hnx.le), inv_mul_eq_div, le_div_iff₀ hnx]
        linarith
    have hconc := mubShadow_concentrates (n := m) (M := M) hM_pos
      (norm_decodedSuffixState out ψ) pSub (fun f ↦ Cslib.Probability.PMF.pi_apply _ f) hη0
    have hmono_M :
        2 * (2 ^ m : ℝ) * Real.exp (-(M : ℝ) *
          min ((ε ^ 2 / 16) ^ 2 / (8 * (2 ^ m : ℝ)))
            ((ε ^ 2 / 16) / (2 * ((2 ^ m : ℝ) + 3)))) ≤
        2 * (2 ^ m : ℝ) * Real.exp (-(tomographySamples m ε δ : ℝ) *
          min ((ε ^ 2 / 16) ^ 2 / (8 * (2 ^ m : ℝ)))
            ((ε ^ 2 / 16) / (2 * ((2 ^ m : ℝ) + 3)))) := by
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
      have hM_r : (tomographySamples m ε δ : ℝ) ≤ (M : ℝ) := Nat.cast_le.mpr hM_ge
      have hmin_nn : 0 ≤ min ((ε ^ 2 / 16) ^ 2 / (8 * (2 ^ m : ℝ)))
          ((ε ^ 2 / 16) / (2 * ((2 ^ m : ℝ) + 3))) := le_min (by positivity) (by positivity)
      nlinarith
    have hbd := hmono_M.trans (tomographySamples_cond hm hε0 hε1 hδ0)
    have hle_real : (pSub.toOuterMeasure BadSub).toReal ≤ δ / 2 :=
      (ENNReal.toReal_mono
        (ne_top_of_le_ne_top ENNReal.one_ne_top (pmf_toOuterMeasure_le_one pSub _))
        (pSub.toOuterMeasure.mono hsubF)).trans (hconc.trans hbd)
    have hfin : pSub.toOuterMeasure BadSub ≠ ⊤ :=
      ne_top_of_le_ne_top ENNReal.one_ne_top (pmf_toOuterMeasure_le_one pSub _)
    rw [← ENNReal.ofReal_toReal hfin]
    exact ENNReal.ofReal_le_ofReal hle_real
  exact h1.trans (add_le_add htooFew (hextract.trans hsub_conc))

end

end Papers.arxiv_2308_07014
