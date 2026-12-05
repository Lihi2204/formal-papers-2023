module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammed S. Al-Abiad, Md. Zoheb Hassan, Md.
   Jahangir Hossain, "Decentralized Model Dissemination Empowered Federated Learning in mmWave
   Aerial-Terrestrial Integrated Networks", arXiv:2303.00032 (v1),
   https://arxiv.org/abs/2303.00032v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Data.ZMod.Basic
public import Papers.arxiv_2303_00032.Defs

/-!
# Decentralized XOR Model Dissemination and Conflict Graph Soundness

Formalization of UAV-to-UAV side information, XOR packet encoding and instant decodability, and the
FedMoD dissemination conflict graph and independent-set soundness under standard Lean axioms from
`arXiv:2303.00032v1`.

## Main declarations

* `Papers.arxiv_2303_00032.unknownModels`, `Papers.arxiv_2303_00032.initKnownModels`,
  `Papers.arxiv_2303_00032.HasAllModels`, `Papers.arxiv_2303_00032.wantingUAVs`.
* `Papers.arxiv_2303_00032.xorEncode`, `Papers.arxiv_2303_00032.IsNonInnovative`,
  `Papers.arxiv_2303_00032.IsInstantlyDecodable`, `Papers.arxiv_2303_00032.IsDecodableTarget`,
  `Papers.arxiv_2303_00032.xor_decode_of_isDecodableTarget`,
  `Papers.arxiv_2303_00032.bitvec_xor_decode_of_isDecodableTarget`.
* `Papers.arxiv_2303_00032.DissemAssoc`, `Papers.arxiv_2303_00032.IsValidDissemAssoc`,
  `Papers.arxiv_2303_00032.dissemVertexWeight`, `Papers.arxiv_2303_00032.dissemScheduleWeight`,
  `Papers.arxiv_2303_00032.dissemConflictGraph`,
  `Papers.arxiv_2303_00032.indepSet_pairwise_isDecodableTarget`,
  `Papers.arxiv_2303_00032.indepSet_isDecodableTarget`,
  `Papers.arxiv_2303_00032.indepSet_bitvec_xor_decode`.

## Source correspondence

From `UAV_V5_archived.tex` (`arXiv:2303.00032v1`):
* Section III-A.3 (lines 356–366): `unknownModels`, `initKnownModels`, `HasAllModels`,
  `wantingUAVs`.
* Section III-B (, , lines 373–411): `xorEncode`, `IsNonInnovative`,
  `IsInstantlyDecodable`, `IsDecodableTarget`, `DissemAssoc`, `IsValidDissemAssoc`,
  `dissemVertexWeight`, `dissemConflictGraph`, `indepSet_half_duplex`, `indepSet_unique_tx`,
  `indepSet_uniform_rate`, `indepSet_pairwise_isDecodableTarget`, `indepSet_isDecodableTarget`,
  `indepSet_bitvec_xor_decode`.

## Formalization notes

* Section III-B, line 406 (**CC1**) writes $(m, m') \notin \mathcal{H}^l_{k'}(t) \times
  \mathcal{H}^l_k(t)$, which is never satisfied by valid vertices of the same transmitter
  (`not_literalCC1_of_valid`, `exists_valid_dissemCC1_not_literalCC1`); receiver side information
  $(m, m') \notin \mathcal{H}^l_{i'}(t) \times \mathcal{H}^l_i(t)$ (`DissemCC1`) characterizes
  two-model instant decodability (`pair_instantlyDecodable_iff_mem_rx`).
* Section III-B, line 407 (**CC2**) writes $(k = k')$ and $(k \neq k')$ and $(r \neq r')$
  (`literalCC2_iff_false`), whereas the prose and Round 2 (line 465) enforce $r \neq r'$
  (`DissemCC2`) across both identical and distinct transmitters.
-/

public section

namespace Papers.arxiv_2303_00032

open scoped BigOperators

/-! ### Side Information and Dissemination State -/

/-- Set `Finset.univ \ Hk` of local model indices still unknown to a UAV whose known set is `Hk`. -/
def unknownModels {K : Type*} [Fintype K] [DecidableEq K] (Hk : Finset K) : Finset K :=
  Finset.univ \ Hk

theorem unknownModels_def {K : Type*} [Fintype K] [DecidableEq K] (Hk : Finset K) :
    unknownModels Hk = Finset.univ \ Hk := by rfl

@[simp] theorem mem_unknownModels_iff {K : Type*} [Fintype K] [DecidableEq K] {Hk : Finset K}
    {m : K} : m ∈ unknownModels Hk ↔ m ∉ Hk := by simp [unknownModels_def]

theorem disjoint_unknownModels {K : Type*} [Fintype K] [DecidableEq K] (Hk : Finset K) :
    Disjoint Hk (unknownModels Hk) := by
  rw [unknownModels_def]; exact disjoint_sdiff_self_right

@[simp] theorem union_unknownModels {K : Type*} [Fintype K] [DecidableEq K] (Hk : Finset K) :
    Hk ∪ unknownModels Hk = Finset.univ := by
  rw [unknownModels_def, Finset.union_sdiff_of_subset (Finset.subset_univ Hk)]

/-- Initial side-information set `{k}` when UAV `k` knows only its own cluster aggregate. -/
def initKnownModels {K : Type*} (k : K) : Finset K := {k}

theorem initKnownModels_def {K : Type*} (k : K) : initKnownModels k = {k} := by rfl

@[simp] theorem mem_initKnownModels_iff {K : Type*} {j k : K} : j ∈ initKnownModels k ↔ j = k := by
  simp [initKnownModels_def]

@[simp] theorem unknownModels_initKnownModels {K : Type*} [Fintype K] [DecidableEq K] (k : K) :
    unknownModels (initKnownModels k) = Finset.univ.erase k := by
  ext j; simp [unknownModels_def, initKnownModels_def, eq_comm]

/-- Full model consensus predicate stating that a UAV holds the local models of all UAVs in `K`. -/
def HasAllModels {K : Type*} [Fintype K] (Hk : Finset K) : Prop := Hk = Finset.univ

theorem hasAllModels_def {K : Type*} [Fintype K] (Hk : Finset K) :
    HasAllModels Hk = (Hk = Finset.univ) := by rfl

@[simp] theorem hasAllModels_iff {K : Type*} [Fintype K] {Hk : Finset K} :
    HasAllModels Hk ↔ Hk = Finset.univ := by rfl

theorem hasAllModels_iff_unknownModels_eq_empty {K : Type*} [Fintype K] [DecidableEq K]
    {Hk : Finset K} : HasAllModels Hk ↔ unknownModels Hk = ∅ := by
  rw [hasAllModels_iff, unknownModels_def, Finset.sdiff_eq_empty_iff_subset]
  exact ⟨fun h ↦ h ▸ Finset.Subset.refl _,
    fun h ↦ Finset.eq_univ_of_forall fun x ↦ h (Finset.mem_univ x)⟩

/-- Set of wanting UAVs whose unknown model set is nonempty. -/
def wantingUAVs {K : Type*} [Fintype K] [DecidableEq K] (H : K → Finset K) : Finset K :=
  Finset.univ.filter fun i ↦ (unknownModels (H i)).Nonempty

theorem wantingUAVs_def {K : Type*} [Fintype K] [DecidableEq K] (H : K → Finset K) :
    wantingUAVs H = Finset.univ.filter fun i ↦ (unknownModels (H i)).Nonempty := by rfl

@[simp] theorem mem_wantingUAVs_iff {K : Type*} [Fintype K] [DecidableEq K] {H : K → Finset K}
    {i : K} : i ∈ wantingUAVs H ↔ (unknownModels (H i)).Nonempty := by simp [wantingUAVs_def]

theorem mem_wantingUAVs_iff_not_hasAllModels {K : Type*} [Fintype K] [DecidableEq K]
    {H : K → Finset K} {i : K} : i ∈ wantingUAVs H ↔ ¬ HasAllModels (H i) := by
  rw [mem_wantingUAVs_iff, hasAllModels_iff_unknownModels_eq_empty, Finset.nonempty_iff_ne_empty]

theorem wantingUAVs_eq_empty_iff {K : Type*} [Fintype K] [DecidableEq K] {H : K → Finset K} :
    wantingUAVs H = ∅ ↔ ∀ i : K, HasAllModels (H i) := by
  simp only [Finset.eq_empty_iff_forall_notMem, mem_wantingUAVs_iff_not_hasAllModels, not_not]

/-! ### XOR Model Encoding and Instant Decodability -/

/-- Encoded packet `∑ m ∈ C, models m` formed by summing (XOR-combining in characteristic two)
the models indexed by `C`. -/
def xorEncode {K M : Type*} [AddCommMonoid M] (models : K → M) (C : Finset K) : M :=
  ∑ m ∈ C, models m

theorem xorEncode_def {K M : Type*} [AddCommMonoid M] (models : K → M) (C : Finset K) :
    xorEncode models C = ∑ m ∈ C, models m := by rfl

@[simp] theorem xorEncode_empty {K M : Type*} [AddCommMonoid M] (models : K → M) :
    xorEncode models ∅ = 0 := by simp [xorEncode_def]

@[simp] theorem xorEncode_singleton {K M : Type*} [AddCommMonoid M] (models : K → M) (m : K) :
    xorEncode models {m} = models m := by simp [xorEncode_def]

theorem xorEncode_pair {K M : Type*} [DecidableEq K] [AddCommMonoid M] (models : K → M)
    {m₁ m₂ : K} (hne : m₁ ≠ m₂) :
    xorEncode models {m₁, m₂} = models m₁ + models m₂ := by simp [xorEncode_def, hne]

/-- A coded model `C` is non-innovative for receiver side information `Hi` if `C ⊆ Hi`. -/
def IsNonInnovative {K : Type*} (Hi C : Finset K) : Prop := C ⊆ Hi

theorem isNonInnovative_def {K : Type*} (Hi C : Finset K) :
    IsNonInnovative Hi C = (C ⊆ Hi) := by rfl

@[simp] theorem isNonInnovative_iff {K : Type*} {Hi C : Finset K} :
    IsNonInnovative Hi C ↔ C ⊆ Hi := by rfl

theorem isNonInnovative_iff_sdiff_eq_empty {K : Type*} [DecidableEq K] {Hi C : Finset K} :
    IsNonInnovative Hi C ↔ C \ Hi = ∅ := by
  rw [isNonInnovative_iff, Finset.sdiff_eq_empty_iff_subset]

/-- A coded model `C` is instantly decodable for `Hi` if `(C \ Hi).card = 1`. -/
def IsInstantlyDecodable {K : Type*} [DecidableEq K] (Hi C : Finset K) : Prop :=
  (C \ Hi).card = 1

theorem isInstantlyDecodable_def {K : Type*} [DecidableEq K] (Hi C : Finset K) :
    IsInstantlyDecodable Hi C = ((C \ Hi).card = 1) := by rfl

@[simp] theorem isInstantlyDecodable_iff {K : Type*} [DecidableEq K] {Hi C : Finset K} :
    IsInstantlyDecodable Hi C ↔ (C \ Hi).card = 1 := by rfl

/-- Targeted instant decodability predicate `C \ Hi = {m}` identifying `m` as the unique unknown
model in `C`. -/
def IsDecodableTarget {K : Type*} [DecidableEq K] (Hi C : Finset K) (m : K) : Prop :=
  C \ Hi = {m}

theorem isDecodableTarget_def {K : Type*} [DecidableEq K] (Hi C : Finset K) (m : K) :
    IsDecodableTarget Hi C m = (C \ Hi = {m}) := by rfl

@[simp] theorem isDecodableTarget_iff {K : Type*} [DecidableEq K] {Hi C : Finset K} {m : K} :
    IsDecodableTarget Hi C m ↔ C \ Hi = {m} := by rfl

theorem isInstantlyDecodable_iff_exists_target {K : Type*} [DecidableEq K] {Hi C : Finset K} :
    IsInstantlyDecodable Hi C ↔ ∃ m, IsDecodableTarget Hi C m := by simp [Finset.card_eq_one]

theorem IsDecodableTarget.isInstantlyDecodable {K : Type*} [DecidableEq K] {Hi C : Finset K}
    {m : K} (h : IsDecodableTarget Hi C m) : IsInstantlyDecodable Hi C :=
  isInstantlyDecodable_iff_exists_target.2 ⟨m, h⟩

theorem not_isNonInnovative_of_isInstantlyDecodable {K : Type*} [DecidableEq K] {Hi C : Finset K}
    (h : IsInstantlyDecodable Hi C) : ¬ IsNonInnovative Hi C := by
  rw [isNonInnovative_iff_sdiff_eq_empty]
  intro hemp; have hcard : (C \ Hi).card = 1 := h; simp [hemp] at hcard

private lemma bitvec_add_self {s : ℕ} (x : Fin s → ZMod 2) : x + x = 0 := by
  ext j; change x j + x j = 0; generalize x j = z; fin_cases z <;> rfl

/-- Exact XOR decoding theorem: in any `AddCommGroup` of exponent two (`∀ x, x + x = 0`), adding
the locally stored models `∑ j ∈ C ∩ Hi, models j` to `xorEncode models C` when
`IsDecodableTarget Hi C m` holds recovers `models m`. -/
theorem xor_decode_of_isDecodableTarget {K M : Type*} [DecidableEq K] [AddCommGroup M]
    (hxor : ∀ x : M, x + x = 0) (models : K → M) {Hi C : Finset K} {m : K}
    (hdec : IsDecodableTarget Hi C m) :
    xorEncode models C + ∑ j ∈ C ∩ Hi, models j = models m := by
  calc
    xorEncode models C + ∑ j ∈ C ∩ Hi, models j
      = (∑ j ∈ C \ Hi, models j + ∑ j ∈ C ∩ Hi, models j) + ∑ j ∈ C ∩ Hi, models j := by
        rw [xorEncode_def, ← Finset.sum_union (Finset.disjoint_sdiff_inter C Hi),
          Finset.sdiff_union_inter]
    _ = models m := by rw [hdec, Finset.sum_singleton, add_assoc, hxor, add_zero]

/-- Unconditional bitvector XOR decoding theorem on `Fin s → ZMod 2`. -/
theorem bitvec_xor_decode_of_isDecodableTarget {K : Type*} [DecidableEq K] {s : ℕ}
    (models : K → Fin s → ZMod 2) {Hi C : Finset K} {m : K} (hdec : IsDecodableTarget Hi C m) :
    xorEncode models C + ∑ j ∈ C ∩ Hi, models j = models m :=
  xor_decode_of_isDecodableTarget (fun x ↦ bitvec_add_self x) models hdec

private lemma butterfly_xor_decode {M : Type*} [AddCommGroup M] (hxor : ∀ x : M, x + x = 0)
    (w₁ w₂ : M) : (w₁ + w₂) + w₁ = w₂ ∧ (w₁ + w₂) + w₂ = w₁ := by
  refine ⟨?_, ?_⟩
  · rw [add_comm w₁ w₂, add_assoc, hxor, add_zero]
  · rw [add_assoc, hxor, add_zero]

/-- Concrete two-model bitvector XOR decoding corollary on `Fin s → ZMod 2` for `m₁ ≠ m₂`. -/
theorem bitvec_xorEncode_pair_decode {K : Type*} [DecidableEq K] {s : ℕ}
    (models : K → Fin s → ZMod 2) {m₁ m₂ : K} (hne : m₁ ≠ m₂) :
    xorEncode models {m₁, m₂} + models m₁ = models m₂ ∧
      xorEncode models {m₁, m₂} + models m₂ = models m₁ := by
  rw [xorEncode_pair models hne]
  exact butterfly_xor_decode (fun x ↦ bitvec_add_self x) (models m₁) (models m₂)

/-! ### Dissemination Conflict Graph and Independent-Set Soundness -/

/-- Candidate air-to-air dissemination association specifying transmitter `tx`, receiver `rx`,
local model index `model`, and rate `rate`. -/
@[ext]
structure DissemAssoc (K R : Type*) where
  /-- Transmitting UAV index. -/
  tx : K
  /-- Receiving UAV index. -/
  rx : K
  /-- Disseminated model index. -/
  model : K
  /-- Adopted transmission rate. -/
  rate : R
  deriving DecidableEq

/-- Validity predicate for a dissemination vertex: `rx` is a wanting neighbor of `tx`, `model` is
known to `tx` and unknown to `rx`, and `rate` is achievable on `(tx, rx)`. -/
def IsValidDissemAssoc {K R : Type*} [Fintype K] [DecidableEq K]
    (H neighbors : K → Finset K) (achievableRates : K → K → Finset R)
    (v : DissemAssoc K R) : Prop :=
  v.rx ∈ wantingUAVs H ∩ neighbors v.tx ∧
    v.model ∈ H v.tx ∩ unknownModels (H v.rx) ∧
    v.rate ∈ achievableRates v.tx v.rx

theorem isValidDissemAssoc_def {K R : Type*} [Fintype K] [DecidableEq K]
    (H neighbors : K → Finset K) (achievableRates : K → K → Finset R) (v : DissemAssoc K R) :
    IsValidDissemAssoc H neighbors achievableRates v =
      (v.rx ∈ wantingUAVs H ∩ neighbors v.tx ∧
        v.model ∈ H v.tx ∩ unknownModels (H v.rx) ∧
        v.rate ∈ achievableRates v.tx v.rx) := by rfl

@[simp] theorem isValidDissemAssoc_iff {K R : Type*} [Fintype K] [DecidableEq K]
    {H neighbors : K → Finset K} {achievableRates : K → K → Finset R} {v : DissemAssoc K R} :
    IsValidDissemAssoc H neighbors achievableRates v ↔
      v.rx ∈ wantingUAVs H ∩ neighbors v.tx ∧
        v.model ∈ H v.tx ∩ unknownModels (H v.rx) ∧
        v.rate ∈ achievableRates v.tx v.rx := by rfl

theorem IsValidDissemAssoc.model_mem_tx {K R : Type*} [Fintype K] [DecidableEq K]
    {H neighbors : K → Finset K} {achievableRates : K → K → Finset R} {v : DissemAssoc K R}
    (hv : IsValidDissemAssoc H neighbors achievableRates v) : v.model ∈ H v.tx :=
  (Finset.mem_inter.1 hv.2.1).1

theorem IsValidDissemAssoc.model_mem_unknown_rx {K R : Type*} [Fintype K] [DecidableEq K]
    {H neighbors : K → Finset K} {achievableRates : K → K → Finset R}
    {v : DissemAssoc K R} (hv : IsValidDissemAssoc H neighbors achievableRates v) :
    v.model ∈ unknownModels (H v.rx) :=
  (Finset.mem_inter.1 hv.2.1).2

theorem IsValidDissemAssoc.tx_ne_rx {K R : Type*} [Fintype K] [DecidableEq K]
    {H neighbors : K → Finset K} {achievableRates : K → K → Finset R} {v : DissemAssoc K R}
    (hv : IsValidDissemAssoc H neighbors achievableRates v) : v.tx ≠ v.rx := by
  intro heq
  exact (mem_unknownModels_iff.1 hv.model_mem_unknown_rx) (heq ▸ hv.model_mem_tx)

/-- Vertex utility weight `v.rate * N v.tx` balancing link rate and neighbor reachability. -/
def dissemVertexWeight {K : Type*} (v : DissemAssoc K ℝ) (N : K → ℕ) : ℝ :=
  v.rate * (N v.tx : ℝ)

theorem dissemVertexWeight_def {K : Type*} (v : DissemAssoc K ℝ) (N : K → ℕ) :
    dissemVertexWeight v N = v.rate * (N v.tx : ℝ) := by rfl

@[simp] theorem dissemVertexWeight_mk {K : Type*} (tx rx model : K) (rate : ℝ) (N : K → ℕ) :
    dissemVertexWeight ⟨tx, rx, model, rate⟩ N = rate * (N tx : ℝ) := by rfl

/-- Aggregate utility weight `∑ v ∈ S, dissemVertexWeight v N` of a finite schedule `S`. -/
def dissemScheduleWeight {K : Type*} (S : Finset (DissemAssoc K ℝ)) (N : K → ℕ) : ℝ :=
  ∑ v ∈ S, dissemVertexWeight v N

theorem dissemScheduleWeight_def {K : Type*} (S : Finset (DissemAssoc K ℝ)) (N : K → ℕ) :
    dissemScheduleWeight S N = ∑ v ∈ S, dissemVertexWeight v N := by rfl

/-- Literal transmitter-subscript encoding condition `v.tx = v'.tx ∧ v.model ≠ v'.model ∧
¬ (v.model ∈ H v'.tx ∧ v'.model ∈ H v.tx)`. -/
def LiteralCC1 {K R : Type*} (H : K → Finset K) (v v' : DissemAssoc K R) : Prop :=
  v.tx = v'.tx ∧ v.model ≠ v'.model ∧ ¬ (v.model ∈ H v'.tx ∧ v'.model ∈ H v.tx)

theorem literalCC1_def {K R : Type*} (H : K → Finset K) (v v' : DissemAssoc K R) :
    LiteralCC1 H v v' =
      (v.tx = v'.tx ∧ v.model ≠ v'.model ∧ ¬ (v.model ∈ H v'.tx ∧ v'.model ∈ H v.tx)) := by rfl

/-- For any two valid dissemination vertices, `LiteralCC1` never holds because `v.tx = v'.tx`
implies both `v.model` and `v'.model` already belong to `H v.tx = H v'.tx`. -/
theorem not_literalCC1_of_valid {K R : Type*} [Fintype K] [DecidableEq K]
    {H neighbors : K → Finset K} {achievableRates : K → K → Finset R} {v v' : DissemAssoc K R}
    (hv : IsValidDissemAssoc H neighbors achievableRates v)
    (hv' : IsValidDissemAssoc H neighbors achievableRates v') : ¬ LiteralCC1 H v v' := by
  rintro ⟨htx, _, hnot⟩
  exact hnot ⟨htx ▸ hv.model_mem_tx, htx.symm ▸ hv'.model_mem_tx⟩

/-- Literal rate-conflict condition `v.tx = v'.tx ∧ v.tx ≠ v'.tx ∧ v.rate ≠ v'.rate`. -/
def LiteralCC2 {K R : Type*} (v v' : DissemAssoc K R) : Prop :=
  v.tx = v'.tx ∧ v.tx ≠ v'.tx ∧ v.rate ≠ v'.rate

theorem literalCC2_def {K R : Type*} (v v' : DissemAssoc K R) :
    LiteralCC2 v v' = (v.tx = v'.tx ∧ v.tx ≠ v'.tx ∧ v.rate ≠ v'.rate) := by rfl

@[simp] theorem literalCC2_iff_false {K R : Type*} (v v' : DissemAssoc K R) :
    LiteralCC2 v v' ↔ False := ⟨fun ⟨h1, h2, _⟩ ↦ h2 h1, False.elim⟩

/-- Encoding conflict condition: two distinct models transmitted by the same UAV conflict unless
each receiver already holds the other receiver's requested model. -/
def DissemCC1 {K R : Type*} (H : K → Finset K) (v v' : DissemAssoc K R) : Prop :=
  v.tx = v'.tx ∧ v.model ≠ v'.model ∧ ¬ (v.model ∈ H v'.rx ∧ v'.model ∈ H v.rx)

theorem dissemCC1_def {K R : Type*} (H : K → Finset K) (v v' : DissemAssoc K R) :
    DissemCC1 H v v' =
      (v.tx = v'.tx ∧ v.model ≠ v'.model ∧ ¬ (v.model ∈ H v'.rx ∧ v'.model ∈ H v.rx)) := by rfl

/-- Rate conflict condition requiring simultaneously scheduled links to share a common rate. -/
def DissemCC2 {K R : Type*} (v v' : DissemAssoc K R) : Prop := v.rate ≠ v'.rate

theorem dissemCC2_def {K R : Type*} (v v' : DissemAssoc K R) :
    DissemCC2 v v' = (v.rate ≠ v'.rate) := by rfl

/-- Receiver collision condition preventing two distinct transmitters from serving the same UAV. -/
def DissemCC3 {K R : Type*} (v v' : DissemAssoc K R) : Prop := v.tx ≠ v'.tx ∧ v.rx = v'.rx

theorem dissemCC3_def {K R : Type*} (v v' : DissemAssoc K R) :
    DissemCC3 v v' = (v.tx ≠ v'.tx ∧ v.rx = v'.rx) := by rfl

/-- Half-duplex conflict condition preventing any UAV from both transmitting and receiving. -/
def DissemCC4 {K R : Type*} (v v' : DissemAssoc K R) : Prop := v.tx = v'.rx ∨ v'.tx = v.rx

theorem dissemCC4_def {K R : Type*} (v v' : DissemAssoc K R) :
    DissemCC4 v v' = (v.tx = v'.rx ∨ v'.tx = v.rx) := by rfl

private theorem isDecodableTarget_pair_left {K : Type*} [DecidableEq K] {Hi : Finset K}
    {m₁ m₂ : K} (h₁ : m₁ ∉ Hi) (h₂ : m₂ ∈ Hi) : IsDecodableTarget Hi {m₁, m₂} m₁ := by
  rw [isDecodableTarget_iff]; ext x
  simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
  exact ⟨fun ⟨hx, hnot⟩ ↦ hx.resolve_right fun h ↦ hnot (h ▸ h₂), fun hx ↦ ⟨Or.inl hx, hx ▸ h₁⟩⟩

private theorem mem_of_isInstantlyDecodable_pair_right {K : Type*} [DecidableEq K] {Hi : Finset K}
    {m₁ m₂ : K} (hne : m₁ ≠ m₂) (h₁ : m₁ ∉ Hi) (hdec : IsInstantlyDecodable Hi {m₁, m₂}) :
    m₂ ∈ Hi := by
  by_contra h₂
  have hs : ({m₁, m₂} : Finset K) \ Hi = {m₁, m₂} := by
    ext x
    simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, and_iff_left_iff_imp]
    rintro (rfl | rfl) <;> assumption
  have hc : (({m₁, m₂} : Finset K) \ Hi).card = 2 := by rw [hs, Finset.card_pair hne]
  have hc1 : (({m₁, m₂} : Finset K) \ Hi).card = 1 := hdec
  omega

/-- For two distinct models `v.model ≠ v'.model` unknown at `v.rx` and `v'.rx` respectively, the
two-model code `{v.model, v'.model}` is instantly decodable at both receivers if and only if
`v.model ∈ H v'.rx ∧ v'.model ∈ H v.rx`. -/
theorem pair_instantlyDecodable_iff_mem_rx {K R : Type*} [DecidableEq K] {H : K → Finset K}
    {v v' : DissemAssoc K R} (hne : v.model ≠ v'.model) (hun₁ : v.model ∉ H v.rx)
    (hun₂ : v'.model ∉ H v'.rx) :
    (IsInstantlyDecodable (H v.rx) {v.model, v'.model} ∧
        IsInstantlyDecodable (H v'.rx) {v.model, v'.model}) ↔
      (v.model ∈ H v'.rx ∧ v'.model ∈ H v.rx) := by
  refine ⟨fun ⟨h1, h2⟩ ↦ ⟨?_, mem_of_isInstantlyDecodable_pair_right hne hun₁ h1⟩,
    fun ⟨hm, hm'⟩ ↦ ⟨(isDecodableTarget_pair_left hun₁ hm').isInstantlyDecodable,
      (Finset.pair_comm v'.model v.model ▸
        isDecodableTarget_pair_left hun₂ hm).isInstantlyDecodable⟩⟩
  exact mem_of_isInstantlyDecodable_pair_right hne.symm hun₂
    (Finset.pair_comm v.model v'.model ▸ h2)

/-- Undirected dissemination conflict graph on `DissemAssoc K R` connecting distinct vertices that
violate any of `DissemCC1`–`DissemCC4`. -/
def dissemConflictGraph {K R : Type*} (H : K → Finset K) : SimpleGraph (DissemAssoc K R) where
  Adj v v' :=
    v ≠ v' ∧ (DissemCC1 H v v' ∨ DissemCC2 v v' ∨ DissemCC3 v v' ∨ DissemCC4 v v')
  symm := ⟨fun _ _ ↦ by
    rintro ⟨hne, h1 | h2 | h3 | h4⟩
    · exact ⟨hne.symm, Or.inl ⟨h1.1.symm, h1.2.1.symm, fun ⟨a, b⟩ ↦ h1.2.2 ⟨b, a⟩⟩⟩
    · exact ⟨hne.symm, Or.inr (Or.inl h2.symm)⟩
    · exact ⟨hne.symm, Or.inr (Or.inr (Or.inl ⟨h3.1.symm, h3.2.symm⟩))⟩
    · exact ⟨hne.symm, Or.inr (Or.inr (Or.inr h4.symm))⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

@[simp] theorem dissemConflictGraph_adj_iff {K R : Type*} {H : K → Finset K}
    {v v' : DissemAssoc K R} : (dissemConflictGraph H).Adj v v' ↔
      v ≠ v' ∧ (DissemCC1 H v v' ∨ DissemCC2 v v' ∨ DissemCC3 v v' ∨ DissemCC4 v v') := by rfl

/-- Concrete three-UAV counterexample satisfying the standing self-knowledge (`∀ k, k ∈ H k`) and
loopless-neighborhood (`∀ k, k ∉ neighbors k`) invariants, witnessing two valid dissemination
vertices of transmitter `0 : Fin 3` whose two-model code `{1, 0}` is not instantly decodable at
receiver `2` (`DissemCC1` holds), while `LiteralCC1` is false. -/
theorem exists_valid_dissemCC1_not_literalCC1 :
    ∃ (H neighbors : Fin 3 → Finset (Fin 3)) (Rset : Fin 3 → Fin 3 → Finset ℕ)
      (v v' : DissemAssoc (Fin 3) ℕ),
      (∀ k, k ∈ H k) ∧ (∀ k, k ∉ neighbors k) ∧
      IsValidDissemAssoc H neighbors Rset v ∧ IsValidDissemAssoc H neighbors Rset v' ∧
      DissemCC1 H v v' ∧ ¬ IsInstantlyDecodable (H v.rx) {v.model, v'.model} ∧
      ¬ LiteralCC1 H v v' :=
  ⟨![{0, 1}, {1}, {2}], fun k ↦ Finset.univ.erase k, fun _ _ ↦ {1}, ⟨0, 2, 1, 1⟩, ⟨0, 1, 0, 1⟩,
    by decide, by decide,
    by rw [isValidDissemAssoc_iff]; decide, by rw [isValidDissemAssoc_iff]; decide,
    by rw [dissemCC1_def]; decide, by rw [isInstantlyDecodable_iff]; decide,
    by rw [literalCC1_def]; decide⟩

/-- Half-duplex soundness: in an independent set `S` of loop-free vertices, no UAV both transmits
and receives. -/
theorem indepSet_half_duplex {K R : Type*} {H : K → Finset K} {S : Set (DissemAssoc K R)}
    (hS : (dissemConflictGraph H).IsIndepSet S) {v v' : DissemAssoc K R} (hv : v ∈ S)
    (hv' : v' ∈ S) (hne_self : v.tx ≠ v.rx) : v.tx ≠ v'.rx := by
  intro heq
  rcases eq_or_ne v v' with rfl | hne
  · exact hne_self heq
  · exact hS hv hv' hne ⟨hne, Or.inr (Or.inr (Or.inr (Or.inl heq)))⟩

/-- Unique-transmitter soundness: in an independent set `S`, each scheduled receiver is served by
a single transmitter. -/
theorem indepSet_unique_tx {K R : Type*} {H : K → Finset K} {S : Set (DissemAssoc K R)}
    (hS : (dissemConflictGraph H).IsIndepSet S) {v v' : DissemAssoc K R} (hv : v ∈ S)
    (hv' : v' ∈ S) (hrx : v.rx = v'.rx) : v.tx = v'.tx := by
  by_contra htx
  have hne : v ≠ v' := fun h ↦ htx (congrArg DissemAssoc.tx h)
  exact hS hv hv' hne ⟨hne, Or.inr (Or.inr (Or.inl ⟨htx, hrx⟩))⟩

/-- Uniform-rate soundness: all vertices in an independent set `S` adopt the same rate. -/
theorem indepSet_uniform_rate {K R : Type*} {H : K → Finset K} {S : Set (DissemAssoc K R)}
    (hS : (dissemConflictGraph H).IsIndepSet S) {v v' : DissemAssoc K R} (hv : v ∈ S)
    (hv' : v' ∈ S) : v.rate = v'.rate := by
  by_contra hrate
  have hne : v ≠ v' := fun h ↦ hrate (congrArg DissemAssoc.rate h)
  exact hS hv hv' hne ⟨hne, Or.inr (Or.inl hrate)⟩

/-- Pairwise XOR decodability soundness: if two vertices in an independent set `S` share
transmitter `v.tx = v'.tx` with `v.model ≠ v'.model` and request models unknown at their
respective receivers, then `{v.model, v'.model}` is `IsDecodableTarget` at `v.rx` for `v.model`
and at `v'.rx` for `v'.model`. -/
theorem indepSet_pairwise_isDecodableTarget {K R : Type*} [Fintype K] [DecidableEq K]
    {H : K → Finset K} {S : Set (DissemAssoc K R)} (hS : (dissemConflictGraph H).IsIndepSet S)
    {v v' : DissemAssoc K R} (hv : v ∈ S) (hv' : v' ∈ S) (htx : v.tx = v'.tx)
    (hm : v.model ≠ v'.model) (hun₁ : v.model ∈ unknownModels (H v.rx))
    (hun₂ : v'.model ∈ unknownModels (H v'.rx)) :
    IsDecodableTarget (H v.rx) {v.model, v'.model} v.model ∧
      IsDecodableTarget (H v'.rx) {v.model, v'.model} v'.model := by
  have hne : v ≠ v' := fun h ↦ hm (congrArg DissemAssoc.model h)
  have hmem : v.model ∈ H v'.rx ∧ v'.model ∈ H v.rx := by
    by_contra hnot; exact hS hv hv' hne ⟨hne, Or.inl ⟨htx, hm, hnot⟩⟩
  exact ⟨isDecodableTarget_pair_left (mem_unknownModels_iff.1 hun₁) hmem.2,
    Finset.pair_comm v'.model v.model ▸
      isDecodableTarget_pair_left (mem_unknownModels_iff.1 hun₂) hmem.1⟩

/-- Full-code XOR decodability soundness: for any independent set `S` of `dissemConflictGraph H`
and any `v ∈ S` whose requested model `v.model` is unknown at `v.rx`, the coded model
`C = (S.filter fun v' ↦ v'.tx = v.tx).image DissemAssoc.model` transmitted by `v.tx` satisfies
`IsDecodableTarget (H v.rx) C v.model`. -/
theorem indepSet_isDecodableTarget {K R : Type*} [Fintype K] [DecidableEq K]
    {H : K → Finset K} {S : Finset (DissemAssoc K R)}
    (hS : (dissemConflictGraph H).IsIndepSet (S : Set (DissemAssoc K R)))
    {v : DissemAssoc K R} (hv : v ∈ S) (hun : v.model ∈ unknownModels (H v.rx)) :
    IsDecodableTarget (H v.rx)
      ((S.filter fun v' ↦ v'.tx = v.tx).image DissemAssoc.model) v.model := by
  rw [isDecodableTarget_iff]
  ext m
  simp only [Finset.mem_sdiff, Finset.mem_image, Finset.mem_filter, Finset.mem_singleton]
  refine ⟨?_, ?_⟩
  · rintro ⟨⟨v', ⟨hv', htx⟩, rfl⟩, hmnot⟩
    by_contra hne_m
    have hne : v' ≠ v := fun h ↦ hne_m (congrArg DissemAssoc.model h)
    exact hS hv' hv hne ⟨hne, Or.inl ⟨htx, hne_m, fun h ↦ hmnot h.1⟩⟩
  · rintro rfl
    exact ⟨⟨v, ⟨hv, rfl⟩, rfl⟩, mem_unknownModels_iff.1 hun⟩

/-- Full-code bitvector XOR decoding soundness on `Fin s → ZMod 2`: for any independent set `S` of
`dissemConflictGraph H` and any `v ∈ S` with `v.model ∈ unknownModels (H v.rx)`, XOR-combining
the coded transmission from `v.tx` with the locally known models in `H v.rx` recovers
`models v.model`. -/
theorem indepSet_bitvec_xor_decode {K R : Type*} [Fintype K] [DecidableEq K] {s : ℕ}
    (models : K → Fin s → ZMod 2) {H : K → Finset K} {S : Finset (DissemAssoc K R)}
    (hS : (dissemConflictGraph H).IsIndepSet (S : Set (DissemAssoc K R)))
    {v : DissemAssoc K R} (hv : v ∈ S) (hun : v.model ∈ unknownModels (H v.rx)) :
    let C := (S.filter fun v' ↦ v'.tx = v.tx).image DissemAssoc.model
    xorEncode models C + ∑ j ∈ C ∩ H v.rx, models j = models v.model :=
  bitvec_xor_decode_of_isDecodableTarget models (indepSet_isDecodableTarget hS hv hun)

end Papers.arxiv_2303_00032
