module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiangliang Kong, "Locally Repairable
   Convertible Codes With Optimal Access Costs", arXiv:2308.06802,
   https://arxiv.org/abs/2308.06802, DOI: https://doi.org/10.1109/tit.2024.3435346. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Coding.LocallyRepairable.Basic

/-!
# Code Conversion, Access Cost, and Locally Repairable Convertible Codes

This module formalizes code conversions, merge-regime convertible codes, access-cost invariants,
and optimality predicates for Maximum Distance Separable (MDS) convertible codes and locally
repairable convertible codes (LRCCs) under standard Lean axioms:

* Combined rational rate and Singleton-type minimum distance bounds for `(n, k, r)`-LRCs
  (`lrc_rate_and_singleton_bound`).
* Explicitly encoded nonlinear and linear block codes (`EncodedCode`, `LinearEncodedCode`) and
  coordinate relabelling (`reindex`).
* General multi-codeword code conversion (`MessagePartition`, `ConversionProcedure`,
  `ConvertibleCode`) and read / write / total access costs.
* Merge-regime message slicing (`mergeSlice`, `mergeSliceEquiv`), merge-regime convertible codes
  (`MergeConvertibleCode`, `LinearMergeConvertibleCode`), remaining-symbol target sets
  (`targetFinset`, `targetSubFinset`), canonical bridge `toConvertibleCode`, and baseline full-read
  conversion (`defaultMergeConvertibleCode`).
* Nonlinear MDS codes (`IsNonlinearMDS`), MDS convertible codes, LRCCs, optimal LRCCs,
  parameter-wide optimal access-cost predicates (`HasOptimalMDSAccessCost`,
  `HasOptimalLRCCAccessCost`), and a non-MDS optimal LRCC witness over `ZMod 7`.

## Main declarations

* `Papers.arxiv_2308_06802.lrc_rate_and_singleton_bound`: rate and Singleton-type distance bounds
  for `InformationTheory.IsLRC`.
* `Papers.arxiv_2308_06802.EncodedCode`, `Papers.arxiv_2308_06802.LinearEncodedCode`: encoded
  block codes and `reindex`.
* `Papers.arxiv_2308_06802.MessagePartition`, `Papers.arxiv_2308_06802.ConversionProcedure`,
  `Papers.arxiv_2308_06802.ConvertibleCode`: general code conversion procedures, convertible
  codes, and access costs.
* `Papers.arxiv_2308_06802.mergeSlice`, `Papers.arxiv_2308_06802.mergeSliceEquiv`,
  `Papers.arxiv_2308_06802.MergeConvertibleCode`,
  `Papers.arxiv_2308_06802.LinearMergeConvertibleCode`,
  `Papers.arxiv_2308_06802.defaultMergeConvertibleCode`: merge-regime convertible codes,
  remaining-symbol target finsets, and canonical conversion bridges.
* `Papers.arxiv_2308_06802.IsNonlinearMDS`,
  `Papers.arxiv_2308_06802.MergeConvertibleCode.IsMDSConvertible`,
  `Papers.arxiv_2308_06802.MergeConvertibleCode.IsLRCC`,
  `Papers.arxiv_2308_06802.MergeConvertibleCode.IsOptimalLRCC`,
  `Papers.arxiv_2308_06802.MergeConvertibleCode.HasOptimalMDSAccessCost`,
  `Papers.arxiv_2308_06802.MergeConvertibleCode.HasOptimalLRCCAccessCost`: MDS / LRC / optimal
  access-cost APIs.

## Source correspondence

* Xiangliang Kong, *Locally repairable convertible codes with optimal access costs*,
  `arXiv:2308.06802` (`main.tex`):
  `\label{LRCs}`, `\label{def3}`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2308_06802

open TauCeti InformationTheory

/-! ### Rate and Singleton-type bound for locally repairable codes -/

section SingletonBoundLRC

/-- Combined rational rate bound and Singleton-type minimum Hamming distance bound for a
finite-alphabet `(n, k, r)`-locally repairable code over a nontrivial alphabet `α`. -/
theorem lrc_rate_and_singleton_bound {ι α : Type*} [Fintype ι] [Fintype α] [DecidableEq α]
    [Nontrivial α] {C : Set (ι → α)} {k r : ℕ} (hC : IsLRC C k r) :
    (k : ℚ) / Fintype.card ι ≤ (r : ℚ) / (r + 1) ∧
      C.hammingMinDist ≤ Fintype.card ι - k - ⌈(k : ℚ) / r⌉₊ + 2 := by
  rw [isLRC_iff] at hC
  obtain ⟨hr, hrk, -, hcard, hloc⟩ := hC
  exact ⟨hloc.rate_le (hr.trans hrk) hr hcard, hloc.hammingMinDist_le (hr.trans hrk) hr hcard⟩

end SingletonBoundLRC

/-! ### Explicitly encoded nonlinear and linear block codes -/

section EncodedCodes

/-- An **`(n, k)` encoded block code** over alphabet `F` and coordinate type `ι`, bundling a
codeword set `carrier : Set (ι → F)` with an encoding bijection `encode : (Fin k → F) ≃ carrier`. -/
structure EncodedCode (F ι : Type*) (k : ℕ) where
  /-- Underlying set of codewords in `ι → F`. -/
  carrier : Set (ι → F)
  /-- Bijective message-encoding map from `Fin k → F` onto `carrier`. -/
  encode : (Fin k → F) ≃ carrier

namespace EncodedCode

variable {F ι ι' : Type*} {k : ℕ}

/-- The codeword in `ι → F` encoding a message vector `m : Fin k → F`. -/
def codeword (C : EncodedCode F ι k) (m : Fin k → F) : ι → F := (C.encode m).1
/-- Explicit subtype-projection formula for `EncodedCode.codeword`. -/
theorem codeword_def (C : EncodedCode F ι k) (m : Fin k → F) : C.codeword m = (C.encode m).1 :=
  (rfl)
@[simp]
theorem codeword_mem (C : EncodedCode F ι k) (m : Fin k → F) : C.codeword m ∈ C.carrier :=
  (C.encode m).2
@[simp]
theorem encode_symm_codeword (C : EncodedCode F ι k) (m : Fin k → F) :
    C.encode.symm ⟨C.codeword m, C.codeword_mem m⟩ = m := C.encode.symm_apply_apply m
@[simp]
theorem codeword_encode_symm (C : EncodedCode F ι k) (c : C.carrier) :
    C.codeword (C.encode.symm c) = c.1 := congrArg Subtype.val (C.encode.apply_symm_apply c)
/-- Encoding distinct message vectors produces distinct codewords. -/
theorem injective_codeword (C : EncodedCode F ι k) : Function.Injective C.codeword :=
  fun _ _ h ↦ C.encode.injective (Subtype.ext h)
@[simp]
theorem codeword_inj {C : EncodedCode F ι k} {m₁ m₂ : Fin k → F} :
    C.codeword m₁ = C.codeword m₂ ↔ m₁ = m₂ := C.injective_codeword.eq_iff

/-- The range of `C.codeword` is the underlying codeword set `C.carrier`. -/
@[simp]
theorem range_codeword (C : EncodedCode F ι k) : Set.range C.codeword = C.carrier := by
  ext x
  exact ⟨fun ⟨m, hm⟩ ↦ hm ▸ C.codeword_mem m,
    fun hx ↦ ⟨C.encode.symm ⟨x, hx⟩, C.codeword_encode_symm ⟨x, hx⟩⟩⟩

/-- Two encoded codes with the same `codeword` map are equal. -/
@[ext]
theorem ext {C₁ C₂ : EncodedCode F ι k} (h : ∀ m, C₁.codeword m = C₂.codeword m) : C₁ = C₂ := by
  have hcar : C₁.carrier = C₂.carrier := by
    rw [← C₁.range_codeword, ← C₂.range_codeword, funext h]
  cases C₁ with | mk car₁ enc₁ =>
  cases C₂ with | mk car₂ enc₂ =>
  dsimp only at hcar; subst hcar; congr 1; ext m : 1; exact Subtype.ext (h m)

/-- Over a finite alphabet `F`, `Nat.card C.carrier` equals `(Fintype.card F) ^ k`. -/
theorem natCard_carrier [Fintype F] (C : EncodedCode F ι k) :
    Nat.card C.carrier = (Fintype.card F) ^ k := by
  rw [← Nat.card_congr C.encode, Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_fin]

@[simp]
theorem ncard_carrier [Fintype F] (C : EncodedCode F ι k) :
    C.carrier.ncard = (Fintype.card F) ^ k := by
  rw [← Nat.card_coe_set_eq, natCard_carrier]

/-- Relabel coordinates of `C : EncodedCode F ι k` along `e : ι' ≃ ι` via
`Equiv.arrowCongr e.symm (Equiv.refl F)`. -/
def reindex (C : EncodedCode F ι k) (e : ι' ≃ ι) : EncodedCode F ι' k where
  carrier := Equiv.arrowCongr e.symm (Equiv.refl F) '' C.carrier
  encode := C.encode.trans
    { toFun := fun c ↦ ⟨Equiv.arrowCongr e.symm (Equiv.refl F) c.1, ⟨c.1, c.2, rfl⟩⟩
      invFun := fun d ↦
        ⟨Equiv.arrowCongr e (Equiv.refl F) d.1, by
          obtain ⟨x, hx, hxd⟩ := d.2
          have heq : Equiv.arrowCongr e (Equiv.refl F) d.1 = x := by
            rw [← hxd]; ext i; simp [Equiv.arrowCongr_apply]
          rwa [heq]⟩
      left_inv := fun c ↦ by ext i; simp [Equiv.arrowCongr_apply]
      right_inv := fun d ↦ by ext j; simp [Equiv.arrowCongr_apply] }

@[simp]
theorem reindex_carrier (C : EncodedCode F ι k) (e : ι' ≃ ι) :
    (C.reindex e).carrier = Equiv.arrowCongr e.symm (Equiv.refl F) '' C.carrier := (rfl)
@[simp, grind =]
theorem reindex_codeword (C : EncodedCode F ι k) (e : ι' ≃ ι) (m : Fin k → F) (j : ι') :
    (C.reindex e).codeword m j = C.codeword m (e j) := (rfl)
@[simp]
theorem reindex_refl (C : EncodedCode F ι k) : C.reindex (Equiv.refl ι) = C := by ext m j; rfl
@[simp]
theorem reindex_reindex {ι'' : Type*} (C : EncodedCode F ι k) (e : ι' ≃ ι) (f : ι'' ≃ ι') :
    (C.reindex e).reindex f = C.reindex (f.trans e) := by ext m j; rfl

end EncodedCode

private lemma hammingDist_arrowCongr_symm_refl {F ι ι' : Type*} [Fintype ι] [Fintype ι']
    [DecidableEq F] (e : ι' ≃ ι) (x y : ι → F) :
    hammingDist (Equiv.arrowCongr e.symm (Equiv.refl F) x)
      (Equiv.arrowCongr e.symm (Equiv.refl F) y) = hammingDist x y := by
  classical
  rw [hammingDist, hammingDist]
  refine Finset.card_bij (fun j _ ↦ e j) (fun j hj ↦ ?_) (fun _ _ _ _ h ↦ e.injective h)
    (fun i hi ↦ ⟨e.symm i, ?_, e.apply_symm_apply i⟩)
  · simpa only [Finset.mem_filter, Finset.mem_univ, true_and, Equiv.arrowCongr_apply,
      Function.comp_apply, Equiv.refl_apply, Equiv.symm_symm] using hj
  · simpa only [Finset.mem_filter, Finset.mem_univ, true_and, Equiv.arrowCongr_apply,
      Function.comp_apply, Equiv.refl_apply, Equiv.symm_symm, Equiv.apply_symm_apply] using hi

@[scoped simp]
theorem hammingMinDist_arrowCongr_symm_refl {F ι ι' : Type*} [Fintype ι] [Fintype ι']
    [DecidableEq F] (C : Set (ι → F)) (e : ι' ≃ ι) :
    (Equiv.arrowCongr e.symm (Equiv.refl F) '' C).hammingMinDist = C.hammingMinDist :=
  Set.hammingMinDist_image _ fun x _ y _ _ ↦ hammingDist_arrowCongr_symm_refl e x y

/-- A **linear `[n, k]` encoded block code** over a semiring `F` and coordinate type `ι`,
bundling `code : LinearCode F ι` with `encodeLinear : (Fin k → F) ≃ₗ[F] code`. -/
structure LinearEncodedCode (F : Type*) [Semiring F] (ι : Type*) (k : ℕ) where
  /-- Underlying `F`-linear code `code ≤ ι → F`. -/
  code : LinearCode F ι
  /-- `F`-linear message-encoding isomorphism from `Fin k → F` onto `code`. -/
  encodeLinear : (Fin k → F) ≃ₗ[F] code

namespace LinearEncodedCode

section Semiring

variable {F : Type*} [Semiring F] {ι : Type*} {k : ℕ}

/-- Forget linearity to view `L : LinearEncodedCode F ι k` as an `EncodedCode F ι k`. -/
def toEncodedCode (L : LinearEncodedCode F ι k) : EncodedCode F ι k where
  carrier := (L.code : Set (ι → F))
  encode := L.encodeLinear.toEquiv
/-- Explicit formula for `LinearEncodedCode.toEncodedCode`. -/
theorem toEncodedCode_def (L : LinearEncodedCode F ι k) :
    L.toEncodedCode = { carrier := (L.code : Set (ι → F)), encode := L.encodeLinear.toEquiv } :=
  (rfl)
@[simp]
theorem toEncodedCode_carrier (L : LinearEncodedCode F ι k) :
    L.toEncodedCode.carrier = (L.code : Set (ι → F)) := (rfl)
/-- The codeword in `ι → F` linearly encoding a message vector `m : Fin k → F`. -/
def codeword (L : LinearEncodedCode F ι k) (m : Fin k → F) : ι → F := (L.encodeLinear m).1
/-- Explicit subtype-projection formula for `LinearEncodedCode.codeword`. -/
theorem codeword_def (L : LinearEncodedCode F ι k) (m : Fin k → F) :
    L.codeword m = (L.encodeLinear m).1 := (rfl)
@[simp]
theorem toEncodedCode_codeword (L : LinearEncodedCode F ι k) (m : Fin k → F) :
    L.toEncodedCode.codeword m = L.codeword m := (rfl)
@[simp]
theorem codeword_mem (L : LinearEncodedCode F ι k) (m : Fin k → F) : L.codeword m ∈ L.code :=
  (L.encodeLinear m).2
@[simp]
theorem codeword_zero (L : LinearEncodedCode F ι k) : L.codeword 0 = 0 := by
  rw [codeword_def, map_zero, Submodule.coe_zero]
/-- Linearity of `codeword` under message addition. -/
theorem codeword_add (L : LinearEncodedCode F ι k) (m₁ m₂ : Fin k → F) :
    L.codeword (m₁ + m₂) = L.codeword m₁ + L.codeword m₂ := by
  rw [codeword_def, map_add, Submodule.coe_add, codeword_def, codeword_def]
/-- Linearity of `codeword` under scalar multiplication. -/
theorem codeword_smul (L : LinearEncodedCode F ι k) (c : F) (m : Fin k → F) :
    L.codeword (c • m) = c • L.codeword m := by
  rw [codeword_def, map_smul, Submodule.coe_smul, codeword_def]

/-- Two linear encoded codes with the same `codeword` map are equal. -/
@[ext]
theorem ext {L₁ L₂ : LinearEncodedCode F ι k} (h : ∀ m, L₁.codeword m = L₂.codeword m) :
    L₁ = L₂ := by
  have hcar : (L₁.code : Set (ι → F)) = (L₂.code : Set (ι → F)) := by
    rw [← L₁.toEncodedCode_carrier, ← L₂.toEncodedCode_carrier,
      ← L₁.toEncodedCode.range_codeword, ← L₂.toEncodedCode.range_codeword]
    exact congrArg Set.range (funext h)
  have hcode : L₁.code = L₂.code := SetLike.coe_injective hcar
  cases L₁ with | mk code₁ enc₁ =>
  cases L₂ with | mk code₂ enc₂ =>
  dsimp only at hcode; subst hcode; congr 1; ext m : 1; exact Subtype.ext (h m)

end Semiring

section Field

variable {F : Type*} [Field F] {ι ι' : Type*} {k : ℕ}

@[simp]
theorem finrank_code (L : LinearEncodedCode F ι k) : Module.finrank F L.code = k := by
  rw [← L.encodeLinear.finrank_eq, Module.finrank_fin_fun]

/-- Construct a `LinearEncodedCode F ι k` from any `C : LinearCode F ι` of dimension `k`. -/
noncomputable def ofFinrankEq [Fintype ι] (C : LinearCode F ι) (hdim : Module.finrank F C = k) :
    LinearEncodedCode F ι k where
  code := C
  encodeLinear := LinearEquiv.ofFinrankEq (Fin k → F) C (by rw [Module.finrank_fin_fun, hdim])
@[simp]
theorem ofFinrankEq_code [Fintype ι] (C : LinearCode F ι) (hdim : Module.finrank F C = k) :
    (ofFinrankEq C hdim).code = C := (rfl)

/-- Relabel coordinates of `L : LinearEncodedCode F ι k` along `e : ι' ≃ ι` over a field `F`,
with underlying linear code `TauCeti.reindex L.code e`. -/
noncomputable def reindex (L : LinearEncodedCode F ι k) (e : ι' ≃ ι) :
    LinearEncodedCode F ι' k where
  code := TauCeti.reindex L.code e
  encodeLinear :=
    { toFun := fun m ↦ ⟨fun j ↦ L.codeword m (e j),
        TauCeti.mem_reindex.mpr ⟨L.codeword m, L.codeword_mem m, fun _ ↦ rfl⟩⟩
      map_add' := fun m₁ m₂ ↦ by ext j; simp [L.codeword_add]
      map_smul' := fun c m ↦ by ext j; simp [L.codeword_smul]
      invFun := fun y ↦ L.encodeLinear.symm ⟨fun i ↦ y.1 (e.symm i), by
        obtain ⟨x, hx, hxy⟩ := TauCeti.mem_reindex.mp y.2
        have heq : (fun i ↦ y.1 (e.symm i)) = x := by
          ext i; rw [← hxy (e.symm i), e.apply_symm_apply]
        rwa [heq]⟩
      left_inv := fun m ↦ by
        have heq : (⟨fun i ↦ L.codeword m (e (e.symm i)), by
            simpa only [Equiv.apply_symm_apply] using L.codeword_mem m⟩ : L.code) =
              L.encodeLinear m := by ext i; simp [L.codeword_def]
        exact (congrArg L.encodeLinear.symm heq).trans (L.encodeLinear.symm_apply_apply m)
      right_inv := fun y ↦ by
        ext j
        have happ := congrArg Subtype.val (L.encodeLinear.apply_symm_apply
          ⟨fun i ↦ y.1 (e.symm i), by
            obtain ⟨x, hx, hxy⟩ := TauCeti.mem_reindex.mp y.2
            have heq : (fun i ↦ y.1 (e.symm i)) = x := by
              ext i; rw [← hxy (e.symm i), e.apply_symm_apply]
            rwa [heq]⟩)
        exact (congrFun happ (e j)).trans (by simp) }

@[simp]
theorem reindex_code (L : LinearEncodedCode F ι k) (e : ι' ≃ ι) :
    (L.reindex e).code = TauCeti.reindex L.code e := (rfl)
@[simp, grind =]
theorem reindex_codeword (L : LinearEncodedCode F ι k) (e : ι' ≃ ι) (m : Fin k → F) (j : ι') :
    (L.reindex e).codeword m j = L.codeword m (e j) := (rfl)
@[simp]
theorem toEncodedCode_reindex (L : LinearEncodedCode F ι k) (e : ι' ≃ ι) :
    (L.reindex e).toEncodedCode = L.toEncodedCode.reindex e := by ext m j; rfl

end Field

end LinearEncodedCode

end EncodedCodes

/-! ### General code conversion procedures, convertible codes, and access cost -/

section GeneralConversion

/-- A partition of `Fin M` into `lam` pairwise disjoint ordered blocks of size `k`, given as
embeddings `part : Fin lam → Fin k ↪ Fin M` whose ranges partition `Set.univ`. -/
structure MessagePartition (M lam k : ℕ) where
  /-- Embedding indexing the `i`-th message block of length `k` inside `Fin M`. -/
  part : Fin lam → Fin k ↪ Fin M
  /-- Distinct blocks in the partition have disjoint ranges in `Fin M`. -/
  pairwiseDisjoint : Pairwise fun i j ↦ Disjoint (Set.range (part i)) (Set.range (part j))
  /-- The union of the ranges of all `lam` blocks covers `Fin M`. -/
  iUnion_eq_univ : (⋃ i, Set.range (part i)) = Set.univ

/-- In any `MessagePartition M lam k`, the block count and block size satisfy `lam * k = M`. -/
theorem MessagePartition.mul_eq {M lam k : ℕ} (P : MessagePartition M lam k) : lam * k = M := by
  classical
  let B : Fin lam → Finset (Fin M) := fun i ↦ Finset.univ.map (P.part i)
  have hdisj : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin lam))) B := fun i _ j _ hij ↦
    Finset.disjoint_left.mpr fun _ hxi hxj ↦ by
      obtain ⟨a, -, rfl⟩ := Finset.mem_map.mp hxi; obtain ⟨b, -, hb⟩ := Finset.mem_map.mp hxj
      exact Set.disjoint_left.mp (P.pairwiseDisjoint hij) ⟨a, rfl⟩ ⟨b, hb⟩
  have huniv : Finset.univ.biUnion B = Finset.univ := Finset.eq_univ_iff_forall.mpr fun x ↦ by
    obtain ⟨i, a, ha⟩ := Set.mem_iUnion.mp (P.iUnion_eq_univ.symm ▸ Set.mem_univ x)
    exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i,
      Finset.mem_map.mpr ⟨a, Finset.mem_univ a, ha⟩⟩
  have hcard := congrArg Finset.card huniv
  rw [Finset.card_biUnion hdisj] at hcard; simpa [B] using hcard

/-- A **code conversion procedure** from `CI : EncodedCode F ιI kI` to `CF : EncodedCode F ιF kF`
with respect to partitions `PI` and `PF` of `Fin (Nat.lcm kI kF)`. -/
structure ConversionProcedure {F ιI ιF : Type*} {kI kF : ℕ}
    (CI : EncodedCode F ιI kI) (CF : EncodedCode F ιF kF)
    (PI : MessagePartition (Nat.lcm kI kF) (Nat.lcm kI kF / kI) kI)
    (PF : MessagePartition (Nat.lcm kI kF) (Nat.lcm kI kF / kF) kF) where
  /-- Coordinates read (accessed) from each initial codeword `i`. -/
  readCoords : Fin (Nat.lcm kI kF / kI) → Finset ιI
  /-- Coordinates in each initial codeword `i` that remain unchanged in the final codewords. -/
  remainCoords : Fin (Nat.lcm kI kF / kI) → Finset ιI
  /-- Injective placement of remaining coordinates from codeword `i` into final positions. -/
  targetCoord : ∀ i : Fin (Nat.lcm kI kF / kI), remainCoords i ↪ Fin (Nat.lcm kI kF / kF) × ιF
  /-- Remaining coordinates from distinct initial codewords map to disjoint final positions. -/
  pairwiseDisjoint_target :
    Pairwise fun i₁ i₂ ↦ Disjoint (Set.range (targetCoord i₁)) (Set.range (targetCoord i₂))
  /-- Reconstruction map computing each new final codeword symbol from accessed initial symbols. -/
  reconstructNew : (∀ i, readCoords i → F) → Fin (Nat.lcm kI kF / kF) × ιF → F
  /-- Every remaining coordinate `u : remainCoords i` is copied verbatim into `targetCoord i u`. -/
  remain_eq : ∀ (m : Fin (Nat.lcm kI kF) → F) (i : Fin (Nat.lcm kI kF / kI)) (u : remainCoords i),
    CF.codeword (m ∘ PF.part (targetCoord i u).1) (targetCoord i u).2 =
      CI.codeword (m ∘ PI.part i) u.1
  /-- Every non-remaining final coordinate `p` is reconstructed from accessed initial symbols. -/
  new_eq : ∀ (m : Fin (Nat.lcm kI kF) → F) (p : Fin (Nat.lcm kI kF / kF) × ιF),
    p ∉ (⋃ i, Set.range (targetCoord i)) →
      CF.codeword (m ∘ PF.part p.1) p.2 =
        reconstructNew (fun i a ↦ CI.codeword (m ∘ PI.part i) a.1) p

namespace ConversionProcedure

variable {F ιI ιF : Type*} {kI kF : ℕ}
  {CI : EncodedCode F ιI kI} {CF : EncodedCode F ιF kF}
  {PI : MessagePartition (Nat.lcm kI kF) (Nat.lcm kI kF / kI) kI}
  {PF : MessagePartition (Nat.lcm kI kF) (Nat.lcm kI kF / kF) kF}

/-- Total number of symbols read across all initial codewords during conversion. -/
def readAccessCost (T : ConversionProcedure CI CF PI PF) : ℕ := ∑ i, (T.readCoords i).card
/-- Explicit sum formula for `ConversionProcedure.readAccessCost`. -/
theorem readAccessCost_def (T : ConversionProcedure CI CF PI PF) :
    T.readAccessCost = ∑ i, (T.readCoords i).card := (rfl)
/-- Total number of new symbols written across all final codewords during conversion. -/
def writeAccessCost [Fintype ιF] (T : ConversionProcedure CI CF PI PF) : ℕ :=
  (Nat.lcm kI kF / kF) * Fintype.card ιF - ∑ i, (T.remainCoords i).card
/-- Explicit formula for `ConversionProcedure.writeAccessCost`. -/
theorem writeAccessCost_def [Fintype ιF] (T : ConversionProcedure CI CF PI PF) :
    T.writeAccessCost =
      (Nat.lcm kI kF / kF) * Fintype.card ιF - ∑ i, (T.remainCoords i).card := (rfl)
/-- Total access cost of a conversion procedure, equal to `readAccessCost + writeAccessCost`. -/
def accessCost [Fintype ιF] (T : ConversionProcedure CI CF PI PF) : ℕ :=
  T.readAccessCost + T.writeAccessCost
/-- Explicit sum formula for `ConversionProcedure.accessCost`. -/
theorem accessCost_def [Fintype ιF] (T : ConversionProcedure CI CF PI PF) :
    T.accessCost = T.readAccessCost + T.writeAccessCost := (rfl)

private lemma ncard_iUnion_range_targetCoord (T : ConversionProcedure CI CF PI PF) :
    (⋃ i, Set.range (T.targetCoord i)).ncard = ∑ i, (T.remainCoords i).card := by
  classical
  let B : Fin (Nat.lcm kI kF / kI) → Finset (Fin (Nat.lcm kI kF / kF) × ιF) :=
    fun i ↦ Finset.univ.map (T.targetCoord i)
  have hdisj : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin (Nat.lcm kI kF / kI)))) B :=
    fun i₁ _ i₂ _ hij ↦ Finset.disjoint_left.mpr fun _ hp₁ hp₂ ↦ by
      obtain ⟨u₁, -, rfl⟩ := Finset.mem_map.mp hp₁; obtain ⟨u₂, -, hu₂⟩ := Finset.mem_map.mp hp₂
      exact Set.disjoint_left.mp (T.pairwiseDisjoint_target hij) ⟨u₁, rfl⟩ ⟨u₂, hu₂⟩
  have hcoe : (↑(Finset.univ.biUnion B) : Set (Fin (Nat.lcm kI kF / kF) × ιF)) =
      ⋃ i, Set.range (T.targetCoord i) := by ext p; simp [B]
  rw [← hcoe, Set.ncard_coe_finset, Finset.card_biUnion hdisj]; simp [B]

/-- Non-truncation bound on the total number of remaining coordinates. -/
theorem sum_card_remainCoords_le [Fintype ιF] (T : ConversionProcedure CI CF PI PF) :
    ∑ i, (T.remainCoords i).card ≤ (Nat.lcm kI kF / kF) * Fintype.card ιF := by
  have hsum := Set.ncard_add_ncard_compl (⋃ i, Set.range (T.targetCoord i))
  rw [T.ncard_iUnion_range_targetCoord, Nat.card_eq_fintype_card, Fintype.card_prod,
    Fintype.card_fin] at hsum; omega

/-- `writeAccessCost` equals the exact cardinality of `(⋃ i, Set.range (T.targetCoord i))ᶜ`. -/
theorem writeAccessCost_eq_ncard_compl [Fintype ιF] (T : ConversionProcedure CI CF PI PF) :
    T.writeAccessCost = (⋃ i, Set.range (T.targetCoord i))ᶜ.ncard := by
  have hsum := Set.ncard_add_ncard_compl (⋃ i, Set.range (T.targetCoord i))
  rw [T.ncard_iUnion_range_targetCoord, Nat.card_eq_fintype_card, Fintype.card_prod,
    Fintype.card_fin] at hsum
  rw [writeAccessCost_def]; omega

end ConversionProcedure

/-- An **`(n^I, k^I; n^F, k^F)` convertible code** over `F`, bundling `initialCode`, `finalCode`,
message partitions `initialPartition` and `finalPartition`, and `procedure`. -/
structure ConvertibleCode (F ιI : Type*) (kI : ℕ) (ιF : Type*) (kF : ℕ) where
  /-- Initial `(n^I, k^I)` encoded code. -/
  initialCode : EncodedCode F ιI kI
  /-- Final `(n^F, k^F)` encoded code. -/
  finalCode : EncodedCode F ιF kF
  /-- Partition of `Fin (Nat.lcm kI kF)` into blocks of size `kI` for the initial codewords. -/
  initialPartition : MessagePartition (Nat.lcm kI kF) (Nat.lcm kI kF / kI) kI
  /-- Partition of `Fin (Nat.lcm kI kF)` into blocks of size `kF` for the final codewords. -/
  finalPartition : MessagePartition (Nat.lcm kI kF) (Nat.lcm kI kF / kF) kF
  /-- Conversion procedure transforming the initial codewords into the final codewords. -/
  procedure : ConversionProcedure initialCode finalCode initialPartition finalPartition

namespace ConvertibleCode

variable {F ιI ιF : Type*} {kI kF : ℕ}

/-- Read access cost of a convertible code, defined as `procedure.readAccessCost`. -/
def readAccessCost (C : ConvertibleCode F ιI kI ιF kF) : ℕ := C.procedure.readAccessCost
/-- Explicit formula for `ConvertibleCode.readAccessCost`. -/
theorem readAccessCost_def (C : ConvertibleCode F ιI kI ιF kF) :
    C.readAccessCost = C.procedure.readAccessCost := (rfl)
/-- Write access cost of a convertible code, defined as `procedure.writeAccessCost`. -/
def writeAccessCost [Fintype ιF] (C : ConvertibleCode F ιI kI ιF kF) : ℕ :=
  C.procedure.writeAccessCost
/-- Explicit formula for `ConvertibleCode.writeAccessCost`. -/
theorem writeAccessCost_def [Fintype ιF] (C : ConvertibleCode F ιI kI ιF kF) :
    C.writeAccessCost = C.procedure.writeAccessCost := (rfl)
/-- Total access cost of a convertible code, defined as `procedure.accessCost`. -/
def accessCost [Fintype ιF] (C : ConvertibleCode F ιI kI ιF kF) : ℕ := C.procedure.accessCost
/-- Explicit formula for `ConvertibleCode.accessCost`. -/
theorem accessCost_def [Fintype ιF] (C : ConvertibleCode F ιI kI ιF kF) :
    C.accessCost = C.procedure.accessCost := (rfl)
/-- The access cost of a convertible code is the sum of its read and write access costs. -/
theorem accessCost_eq_add [Fintype ιF] (C : ConvertibleCode F ιI kI ιF kF) :
    C.accessCost = C.readAccessCost + C.writeAccessCost := (rfl)

end ConvertibleCode

end GeneralConversion

/-! ### Merge-regime message slicing and convertible codes -/

section MergeRegime

/-- Block-row index bijection `Fin ζ × Fin k ≃ Fin (ζ * k)` sending `(i, j)` to `i * k + j`. -/
def mergeIndexEquiv (ζ k : ℕ) : Fin ζ × Fin k ≃ Fin (ζ * k) where
  toFun p := ⟨p.1.1 * k + p.2.1, by nlinarith [p.1.isLt, p.2.isLt]⟩
  invFun idx :=
    have hk : 0 < k := by have := idx.isLt; nlinarith
    (⟨idx.1 / k, Nat.div_lt_of_lt_mul (by have := idx.isLt; nlinarith)⟩,
      ⟨idx.1 % k, Nat.mod_lt _ hk⟩)
  left_inv := fun ⟨i, j⟩ ↦ by
    have hk : 0 < k := Nat.zero_le j.1 |>.trans_lt j.isLt
    have hdiv : (i.1 * k + j.1) / k = i.1 := by
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ hk, Nat.div_eq_of_lt j.isLt, zero_add]
    have hmod : (i.1 * k + j.1) % k = j.1 := by
      rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt j.isLt]
    ext <;> [exact hdiv; exact hmod]
  right_inv idx := by ext; dsimp only; rw [Nat.mul_comm, Nat.div_add_mod]

@[simp]
theorem mergeIndexEquiv_apply_val {ζ k : ℕ} (i : Fin ζ) (j : Fin k) :
    (mergeIndexEquiv ζ k (i, j)).1 = i.1 * k + j.1 := (rfl)

/-- Extract the `i`-th contiguous message block of length `k` from `m : Fin (ζ * k) → F`. -/
def mergeSlice {F : Type*} {k ζ : ℕ} (m : Fin (ζ * k) → F) (i : Fin ζ) (j : Fin k) : F :=
  m ⟨i.1 * k + j.1, by nlinarith [i.isLt, j.isLt]⟩
/-- Explicit index formula for `mergeSlice`. -/
theorem mergeSlice_def {F : Type*} {k ζ : ℕ} (m : Fin (ζ * k) → F) (i : Fin ζ) (j : Fin k) :
    mergeSlice m i j = m ⟨i.1 * k + j.1, by nlinarith [i.isLt, j.isLt]⟩ := (rfl)

/-- Bijection between `Fin (ζ * k) → F` and families of `ζ` message slices `Fin ζ → Fin k → F`. -/
def mergeSliceEquiv {F : Type*} {k ζ : ℕ} : (Fin (ζ * k) → F) ≃ (Fin ζ → Fin k → F) where
  toFun := mergeSlice
  invFun s idx := s ((mergeIndexEquiv ζ k).symm idx).1 ((mergeIndexEquiv ζ k).symm idx).2
  left_inv m := by
    ext idx; obtain ⟨⟨i, j⟩, rfl⟩ := (mergeIndexEquiv ζ k).surjective idx
    simp only [Equiv.symm_apply_apply, mergeSlice_def]; congr 1
  right_inv s := by
    ext i j
    change s ((mergeIndexEquiv ζ k).symm (mergeIndexEquiv ζ k (i, j))).1
      ((mergeIndexEquiv ζ k).symm (mergeIndexEquiv ζ k (i, j))).2 = s i j
    simp

@[simp]
theorem mergeSliceEquiv_apply {F : Type*} {k ζ : ℕ} (m : Fin (ζ * k) → F) :
    mergeSliceEquiv m = mergeSlice m := (rfl)
@[simp, grind =]
theorem mergeSlice_mergeSliceEquiv_symm {F : Type*} {k ζ : ℕ} (s : Fin ζ → Fin k → F)
    (i : Fin ζ) : mergeSlice (mergeSliceEquiv.symm s) i = s i :=
  congrFun (mergeSliceEquiv.apply_symm_apply s) i
@[simp]
theorem mergeSliceEquiv_symm_mergeSlice {F : Type*} {k ζ : ℕ} (m : Fin (ζ * k) → F) :
    mergeSliceEquiv.symm (mergeSlice m) = m := mergeSliceEquiv.symm_apply_apply m
@[simp]
theorem mergeSlice_zero {F : Type*} [Zero F] {k ζ : ℕ} (i : Fin ζ) :
    mergeSlice (0 : Fin (ζ * k) → F) i = 0 := (rfl)
@[simp]
theorem mergeSlice_const {F : Type*} {k ζ : ℕ} (a : F) (i : Fin ζ) :
    mergeSlice (fun _ : Fin (ζ * k) ↦ a) i = fun _ ↦ a := (rfl)
/-- Additivity of `mergeSlice` in the message vector. -/
theorem mergeSlice_add {F : Type*} [Add F] {k ζ : ℕ} (m₁ m₂ : Fin (ζ * k) → F) (i : Fin ζ) :
    mergeSlice (m₁ + m₂) i = mergeSlice m₁ i + mergeSlice m₂ i := (rfl)
/-- Scalar-multiplication compatibility of `mergeSlice`. -/
theorem mergeSlice_smul {R F : Type*} [SMul R F] {k ζ : ℕ} (c : R) (m : Fin (ζ * k) → F)
    (i : Fin ζ) : mergeSlice (c • m) i = c • mergeSlice m i := (rfl)

/-- A **merge-regime `(n^I, k; n^F, ζ * k)` convertible code** over `F`, converting `ζ` initial
codewords encoding `mergeSlice m i` into `finalCode.codeword m`. -/
structure MergeConvertibleCode (F ιI ιF : Type*) (k ζ : ℕ) where
  /-- Initial `(n^I, k)` encoded code. -/
  initialCode : EncodedCode F ιI k
  /-- Final `(n^F, ζ * k)` encoded code. -/
  finalCode : EncodedCode F ιF (ζ * k)
  /-- Accessed coordinate subset `A_i ⊆ ιI` read from the `i`-th initial codeword. -/
  readCoords : Fin ζ → Finset ιI
  /-- Remaining coordinate subset `U_i ⊆ ιI` preserved from the `i`-th initial codeword. -/
  remainCoords : Fin ζ → Finset ιI
  /-- Injective map `T : U_i ↪ ιF` placing remaining symbols into final coordinates. -/
  targetCoord : ∀ i : Fin ζ, remainCoords i ↪ ιF
  /-- Remaining symbols from distinct initial codewords occupy disjoint final coordinates. -/
  pairwiseDisjoint_target :
    Pairwise fun i₁ i₂ ↦ Disjoint (Set.range (targetCoord i₁)) (Set.range (targetCoord i₂))
  /-- Reconstruction map computing each new final coordinate from accessed initial symbols. -/
  reconstructNew : (∀ i : Fin ζ, readCoords i → F) → ιF → F
  /-- Every remaining symbol `targetCoord i u` equals the `u`-th symbol of initial codeword `i`. -/
  remain_eq : ∀ (m : Fin (ζ * k) → F) (i : Fin ζ) (u : remainCoords i),
    finalCode.codeword m (targetCoord i u) = initialCode.codeword (mergeSlice m i) u.1
  /-- Every new final coordinate is reconstructed by `reconstructNew` from accessed symbols. -/
  new_eq : ∀ (m : Fin (ζ * k) → F) (j : ιF),
    j ∉ (⋃ i, Set.range (targetCoord i)) →
      finalCode.codeword m j =
        reconstructNew (fun i a ↦ initialCode.codeword (mergeSlice m i) a.1) j

namespace MergeConvertibleCode

variable {F ιI ιF ιI' ιF' : Type*} {k ζ : ℕ}

/-- Finite set `T(U_i) : Finset ιF` of final coordinates inherited from initial codeword `i`. -/
def targetFinset (M : MergeConvertibleCode F ιI ιF k ζ) (i : Fin ζ) : Finset ιF :=
  Finset.univ.map (M.targetCoord i)
/-- Explicit formula for `MergeConvertibleCode.targetFinset`. -/
theorem targetFinset_def (M : MergeConvertibleCode F ιI ιF k ζ) (i : Fin ζ) :
    M.targetFinset i = Finset.univ.map (M.targetCoord i) := (rfl)
@[simp]
theorem card_targetFinset (M : MergeConvertibleCode F ιI ιF k ζ) (i : Fin ζ) :
    (M.targetFinset i).card = (M.remainCoords i).card := by simp [targetFinset_def]
@[simp, grind =]
theorem mem_targetFinset {M : MergeConvertibleCode F ιI ιF k ζ} {i : Fin ζ} {j : ιF} :
    j ∈ M.targetFinset i ↔ ∃ u : M.remainCoords i, M.targetCoord i u = j := by
  simp [targetFinset_def]
/-- Coercing `M.targetFinset i` to `Set ιF` gives `Set.range (M.targetCoord i)`. -/
theorem coe_targetFinset (M : MergeConvertibleCode F ιI ιF k ζ) (i : Fin ζ) :
    (M.targetFinset i : Set ιF) = Set.range (M.targetCoord i) := by ext j; simp
/-- The remaining-symbol target sets `M.targetFinset i` are pairwise disjoint across `i : Fin ζ`. -/
theorem pairwiseDisjoint_targetFinset (M : MergeConvertibleCode F ιI ιF k ζ) :
    Pairwise fun i₁ i₂ ↦ Disjoint (M.targetFinset i₁) (M.targetFinset i₂) := by
  intro i₁ i₂ hij; rw [← Finset.disjoint_coe, coe_targetFinset, coe_targetFinset]
  exact M.pairwiseDisjoint_target hij

/-- Image `T(S ∩ U_i) : Finset ιF` of `S : Finset ιI` under `M.targetCoord i`. -/
def targetSubFinset [DecidableEq ιI] (M : MergeConvertibleCode F ιI ιF k ζ) (i : Fin ζ)
    (S : Finset ιI) : Finset ιF := (S.subtype (· ∈ M.remainCoords i)).map (M.targetCoord i)
/-- Explicit formula for `MergeConvertibleCode.targetSubFinset`. -/
theorem targetSubFinset_def [DecidableEq ιI] (M : MergeConvertibleCode F ιI ιF k ζ) (i : Fin ζ)
    (S : Finset ιI) :
    M.targetSubFinset i S = (S.subtype (· ∈ M.remainCoords i)).map (M.targetCoord i) := (rfl)
@[simp, grind =]
theorem mem_targetSubFinset [DecidableEq ιI] {M : MergeConvertibleCode F ιI ιF k ζ} {i : Fin ζ}
    {S : Finset ιI} {j : ιF} :
    j ∈ M.targetSubFinset i S ↔ ∃ u : M.remainCoords i, u.1 ∈ S ∧ M.targetCoord i u = j := by
  simp [targetSubFinset_def]
/-- Every `M.targetSubFinset i S` is contained in `M.targetFinset i`. -/
theorem targetSubFinset_subset_targetFinset [DecidableEq ιI] (M : MergeConvertibleCode F ιI ιF k ζ)
    (i : Fin ζ) (S : Finset ιI) : M.targetSubFinset i S ⊆ M.targetFinset i := fun _ hj ↦ by
  obtain ⟨u, -, rfl⟩ := mem_targetSubFinset.mp hj; exact mem_targetFinset.mpr ⟨u, rfl⟩
@[simp]
theorem targetSubFinset_remainCoords [DecidableEq ιI] (M : MergeConvertibleCode F ιI ιF k ζ)
    (i : Fin ζ) : M.targetSubFinset i (M.remainCoords i) = M.targetFinset i := by
  ext j; simp only [mem_targetSubFinset, mem_targetFinset]
  exact ⟨fun ⟨u, _, hu⟩ ↦ ⟨u, hu⟩, fun ⟨u, hu⟩ ↦ ⟨u, u.2, hu⟩⟩
@[simp]
theorem card_targetSubFinset [DecidableEq ιI] (M : MergeConvertibleCode F ιI ιF k ζ) (i : Fin ζ)
    (S : Finset ιI) : (M.targetSubFinset i S).card = (S ∩ M.remainCoords i).card := by
  rw [targetSubFinset_def, Finset.card_map]
  exact Finset.card_bij (fun u _ ↦ u.1)
    (fun u hu ↦ Finset.mem_inter.mpr ⟨Finset.mem_subtype.mp hu, u.2⟩)
    (fun _ _ _ _ h ↦ Subtype.ext h)
    (fun x hx ↦ ⟨⟨x, (Finset.mem_inter.mp hx).2⟩,
      Finset.mem_subtype.mpr (Finset.mem_inter.mp hx).1, rfl⟩)
/-- For `S ⊆ M.remainCoords i`, `(M.targetSubFinset i S).card = S.card`. -/
theorem card_targetSubFinset_of_subset [DecidableEq ιI] {M : MergeConvertibleCode F ιI ιF k ζ}
    {i : Fin ζ} {S : Finset ιI} (hS : S ⊆ M.remainCoords i) :
    (M.targetSubFinset i S).card = S.card := by
  rw [card_targetSubFinset, Finset.inter_eq_left.mpr hS]

/-- Read access cost `∑ i : Fin ζ, |A_i|` of a merge-regime convertible code. -/
def readAccessCost (M : MergeConvertibleCode F ιI ιF k ζ) : ℕ := ∑ i, (M.readCoords i).card
/-- Explicit sum formula for `MergeConvertibleCode.readAccessCost`. -/
theorem readAccessCost_def (M : MergeConvertibleCode F ιI ιF k ζ) :
    M.readAccessCost = ∑ i, (M.readCoords i).card := (rfl)
/-- Write access cost `n^F - ∑ i : Fin ζ, |U_i|` of a merge-regime convertible code. -/
def writeAccessCost [Fintype ιF] (M : MergeConvertibleCode F ιI ιF k ζ) : ℕ :=
  Fintype.card ιF - ∑ i, (M.remainCoords i).card
/-- Explicit formula for `MergeConvertibleCode.writeAccessCost`. -/
theorem writeAccessCost_def [Fintype ιF] (M : MergeConvertibleCode F ιI ιF k ζ) :
    M.writeAccessCost = Fintype.card ιF - ∑ i, (M.remainCoords i).card := (rfl)
/-- Total access cost `readAccessCost + writeAccessCost` of a merge-regime convertible code. -/
def accessCost [Fintype ιF] (M : MergeConvertibleCode F ιI ιF k ζ) : ℕ :=
  M.readAccessCost + M.writeAccessCost
/-- Explicit sum formula for `MergeConvertibleCode.accessCost`. -/
theorem accessCost_def [Fintype ιF] (M : MergeConvertibleCode F ιI ιF k ζ) :
    M.accessCost = M.readAccessCost + M.writeAccessCost := (rfl)

private lemma ncard_iUnion_range_targetCoord (M : MergeConvertibleCode F ιI ιF k ζ) :
    (⋃ i, Set.range (M.targetCoord i)).ncard = ∑ i, (M.remainCoords i).card := by
  classical
  have hdisj : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin ζ))) M.targetFinset :=
    fun i₁ _ i₂ _ hij ↦ M.pairwiseDisjoint_targetFinset hij
  have hcoe : (↑(Finset.univ.biUnion M.targetFinset) : Set ιF) =
      ⋃ i, Set.range (M.targetCoord i) := by ext j; simp
  rw [← hcoe, Set.ncard_coe_finset, Finset.card_biUnion hdisj,
    Finset.sum_congr rfl fun i _ ↦ M.card_targetFinset i]

/-- Non-truncation bound: `∑ i, (M.remainCoords i).card ≤ Fintype.card ιF`. -/
theorem sum_card_remainCoords_le [Fintype ιF] (M : MergeConvertibleCode F ιI ιF k ζ) :
    ∑ i, (M.remainCoords i).card ≤ Fintype.card ιF := by
  have hsum := Set.ncard_add_ncard_compl (⋃ i, Set.range (M.targetCoord i))
  rw [M.ncard_iUnion_range_targetCoord, Nat.card_eq_fintype_card] at hsum; omega

/-- Integer-cast formula for `M.writeAccessCost` without `ℕ`-subtraction truncation. -/
theorem natCast_writeAccessCost [Fintype ιF] (M : MergeConvertibleCode F ιI ιF k ζ) :
    (M.writeAccessCost : ℤ) =
      (Fintype.card ιF : ℤ) - ∑ i : Fin ζ, ((M.remainCoords i).card : ℤ) := by
  rw [writeAccessCost_def, Nat.cast_sub M.sum_card_remainCoords_le, Nat.cast_sum]

/-- `M.writeAccessCost` equals the exact cardinality of `(⋃ i, Set.range (M.targetCoord i))ᶜ`. -/
theorem writeAccessCost_eq_ncard_compl [Fintype ιF] (M : MergeConvertibleCode F ιI ιF k ζ) :
    M.writeAccessCost = (⋃ i, Set.range (M.targetCoord i))ᶜ.ncard := by
  have hsum := Set.ncard_add_ncard_compl (⋃ i, Set.range (M.targetCoord i))
  rw [M.ncard_iUnion_range_targetCoord, Nat.card_eq_fintype_card] at hsum
  rw [writeAccessCost_def]; omega

/-- View `M : MergeConvertibleCode F ιI ιF k ζ` (`1 ≤ k`, `1 ≤ ζ`) as a general `ConvertibleCode`
equipped with the canonical contiguous merge partitions. -/
def toConvertibleCode (M : MergeConvertibleCode F ιI ιF k ζ) (hk : 1 ≤ k) (hζ : 1 ≤ ζ) :
    ConvertibleCode F ιI k ιF (ζ * k) :=
  let hlcm : Nat.lcm k (ζ * k) = ζ * k := Nat.lcm_eq_right (dvd_mul_left k ζ)
  let hlamI : Nat.lcm k (ζ * k) / k = ζ := by rw [hlcm, Nat.mul_div_cancel _ (by omega)]
  let hlamF : Nat.lcm k (ζ * k) / (ζ * k) = 1 := by rw [hlcm, Nat.div_self (Nat.mul_pos hζ hk)]
  let eM := finCongr hlcm
  let eI := finCongr hlamI
  let eF := finCongr hlamF
  let PI : MessagePartition (Nat.lcm k (ζ * k)) (Nat.lcm k (ζ * k) / k) k :=
    { part := fun i ↦ ⟨fun j ↦ eM.symm (mergeIndexEquiv ζ k (eI i, j)), fun _ _ h ↦
        (Prod.mk.inj ((mergeIndexEquiv ζ k).injective (eM.symm.injective h))).2⟩
      pairwiseDisjoint := fun _ _ hij ↦ Set.disjoint_left.mpr fun _ ⟨_, hx₁⟩ ⟨_, hx₂⟩ ↦
        hij (eI.injective (Prod.mk.inj
          ((mergeIndexEquiv ζ k).injective (eM.symm.injective (hx₁.trans hx₂.symm)))).1)
      iUnion_eq_univ := Set.eq_univ_iff_forall.mpr fun x ↦
        let p := (mergeIndexEquiv ζ k).symm (eM x)
        Set.mem_iUnion.mpr ⟨eI.symm p.1, p.2, by simp [p]⟩ }
  let PF : MessagePartition (Nat.lcm k (ζ * k)) (Nat.lcm k (ζ * k) / (ζ * k)) (ζ * k) :=
    { part := fun _ ↦ eM.symm.toEmbedding
      pairwiseDisjoint := fun l₁ l₂ hne ↦
        (hne (eF.injective (Subsingleton.elim (eF l₁) (eF l₂)))).elim
      iUnion_eq_univ := Set.eq_univ_iff_forall.mpr fun x ↦
        Set.mem_iUnion.mpr ⟨eF.symm 0, eM x, by simp⟩ }
  { initialCode := M.initialCode
    finalCode := M.finalCode
    initialPartition := PI
    finalPartition := PF
    procedure :=
      { readCoords := fun i ↦ M.readCoords (eI i)
        remainCoords := fun i ↦ M.remainCoords (eI i)
        targetCoord := fun i ↦ ⟨fun u ↦ (eF.symm 0, M.targetCoord (eI i) u),
          fun _ _ h ↦ (M.targetCoord (eI i)).injective (Prod.mk.inj h).2⟩
        pairwiseDisjoint_target := fun _ _ hij ↦
          Set.disjoint_left.mpr fun _ ⟨u₁, hu₁⟩ ⟨u₂, hu₂⟩ ↦
            Set.disjoint_left.mp (M.pairwiseDisjoint_target (eI.injective.ne hij))
              ⟨u₁, rfl⟩ ⟨u₂, (Prod.mk.inj (hu₁.trans hu₂.symm)).2.symm⟩
        reconstructNew := fun r p ↦ M.reconstructNew
          (fun i' a ↦ r (eI.symm i') ⟨a.1, by simpa only [Equiv.apply_symm_apply] using a.2⟩) p.2
        remain_eq := fun m i u ↦ M.remain_eq (m ∘ eM.symm) (eI i) u
        new_eq := fun m p hp ↦ by
          have hp1 : p.1 = eF.symm 0 :=
            eF.injective (Subsingleton.elim (eF p.1) (eF (eF.symm 0)))
          have hp2 : p.2 ∉ ⋃ i', Set.range (M.targetCoord i') := fun hmem ↦ by
            obtain ⟨i', u, hu⟩ := Set.mem_iUnion.mp hmem
            refine hp (Set.mem_iUnion.mpr ⟨eI.symm i',
              ⟨u.1, by simpa only [Equiv.apply_symm_apply] using u.2⟩, Prod.ext hp1.symm ?_⟩)
            have hu' : M.targetCoord (eI (eI.symm i'))
                ⟨u.1, by simpa only [Equiv.apply_symm_apply] using u.2⟩ =
                  M.targetCoord i' u := by cases eI.apply_symm_apply i'; rfl
            exact hu'.trans hu
          refine (M.new_eq (m ∘ eM.symm) p.2 hp2).trans
            (congrArg (fun f ↦ M.reconstructNew f p.2) ?_)
          ext i' a
          have hmI : m ∘ PI.part (eI.symm i') = mergeSlice (m ∘ eM.symm) i' := by
            ext j
            change m (eM.symm (mergeIndexEquiv ζ k (eI (eI.symm i'), j))) =
              mergeSlice (m ∘ eM.symm) i' j
            rw [eI.apply_symm_apply]; rfl
          change M.initialCode.codeword (mergeSlice (m ∘ eM.symm) i') a.1 =
            M.initialCode.codeword (m ∘ PI.part (eI.symm i')) a.1
          rw [hmI] } }

@[simp]
theorem toConvertibleCode_initialCode (M : MergeConvertibleCode F ιI ιF k ζ) (hk : 1 ≤ k)
    (hζ : 1 ≤ ζ) : (M.toConvertibleCode hk hζ).initialCode = M.initialCode := (rfl)
@[simp]
theorem toConvertibleCode_finalCode (M : MergeConvertibleCode F ιI ιF k ζ) (hk : 1 ≤ k)
    (hζ : 1 ≤ ζ) : (M.toConvertibleCode hk hζ).finalCode = M.finalCode := (rfl)
@[simp]
theorem readAccessCost_toConvertibleCode (M : MergeConvertibleCode F ιI ιF k ζ) (hk : 1 ≤ k)
    (hζ : 1 ≤ ζ) : (M.toConvertibleCode hk hζ).readAccessCost = M.readAccessCost := by
  have hlcm : Nat.lcm k (ζ * k) = ζ * k := Nat.lcm_eq_right (dvd_mul_left k ζ)
  exact Equiv.sum_comp (finCongr (by rw [hlcm, Nat.mul_div_cancel _ (by omega)]))
    fun i ↦ (M.readCoords i).card
@[simp]
theorem writeAccessCost_toConvertibleCode [Fintype ιF] (M : MergeConvertibleCode F ιI ιF k ζ)
    (hk : 1 ≤ k) (hζ : 1 ≤ ζ) :
    (M.toConvertibleCode hk hζ).writeAccessCost = M.writeAccessCost := by
  have hlcm : Nat.lcm k (ζ * k) = ζ * k := Nat.lcm_eq_right (dvd_mul_left k ζ)
  have hlamI : Nat.lcm k (ζ * k) / k = ζ := by rw [hlcm, Nat.mul_div_cancel _ (by omega)]
  have hlamF : Nat.lcm k (ζ * k) / (ζ * k) = 1 := by rw [hlcm, Nat.div_self (Nat.mul_pos hζ hk)]
  change (Nat.lcm k (ζ * k) / (ζ * k)) * Fintype.card ιF -
    ∑ i, (M.remainCoords (finCongr hlamI i)).card = M.writeAccessCost
  rw [hlamF, one_mul, Equiv.sum_comp (finCongr hlamI) fun i ↦ (M.remainCoords i).card,
    writeAccessCost_def]
@[simp]
theorem accessCost_toConvertibleCode [Fintype ιF] (M : MergeConvertibleCode F ιI ιF k ζ)
    (hk : 1 ≤ k) (hζ : 1 ≤ ζ) : (M.toConvertibleCode hk hζ).accessCost = M.accessCost := by
  rw [ConvertibleCode.accessCost_eq_add, readAccessCost_toConvertibleCode,
    writeAccessCost_toConvertibleCode, accessCost_def]

private lemma mem_remainCoords_of_mem_map_symm {s : Finset ιI} {eI : ιI' ≃ ιI} {x : ιI'}
    (hx : x ∈ s.map eI.symm.toEmbedding) : eI x ∈ s := by
  obtain ⟨y, hy, rfl⟩ := Finset.mem_map.mp hx; simpa using hy

/-- Relabel initial and final coordinates of `M : MergeConvertibleCode F ιI ιF k ζ` along
`eI : ιI' ≃ ιI` and `eF : ιF' ≃ ιF`. -/
def reindex (M : MergeConvertibleCode F ιI ιF k ζ) (eI : ιI' ≃ ιI) (eF : ιF' ≃ ιF) :
    MergeConvertibleCode F ιI' ιF' k ζ where
  initialCode := M.initialCode.reindex eI
  finalCode := M.finalCode.reindex eF
  readCoords i := (M.readCoords i).map eI.symm.toEmbedding
  remainCoords i := (M.remainCoords i).map eI.symm.toEmbedding
  targetCoord i :=
    ⟨fun u ↦ eF.symm (M.targetCoord i ⟨eI u.1, mem_remainCoords_of_mem_map_symm u.2⟩),
      fun _ _ h ↦ Subtype.ext <| eI.injective <| Subtype.ext_iff.mp <|
        (M.targetCoord i).injective (eF.symm.injective h)⟩
  pairwiseDisjoint_target _ _ hij :=
    Set.disjoint_left.mpr fun _ ⟨u₁, hu₁⟩ ⟨u₂, hu₂⟩ ↦
      Set.disjoint_left.mp (M.pairwiseDisjoint_target hij)
        ⟨⟨eI u₁.1, mem_remainCoords_of_mem_map_symm u₁.2⟩, rfl⟩
        ⟨⟨eI u₂.1, mem_remainCoords_of_mem_map_symm u₂.2⟩,
          (eF.symm.injective (hu₁.trans hu₂.symm)).symm⟩
  reconstructNew r' j' := M.reconstructNew
    (fun i a ↦ r' i ⟨eI.symm a.1, Finset.mem_map_of_mem eI.symm.toEmbedding a.2⟩) (eF j')
  remain_eq m i u := by
    change M.finalCode.codeword m
      (eF (eF.symm (M.targetCoord i ⟨eI u.1, mem_remainCoords_of_mem_map_symm u.2⟩))) =
        M.initialCode.codeword (mergeSlice m i) (eI u.1)
    rw [eF.apply_symm_apply]
    exact M.remain_eq m i ⟨eI u.1, mem_remainCoords_of_mem_map_symm u.2⟩
  new_eq m j' hj' := by
    have hj : eF j' ∉ ⋃ i, Set.range (M.targetCoord i) := fun hmem ↦ by
      obtain ⟨i, u, hu⟩ := Set.mem_iUnion.mp hmem
      refine hj' (Set.mem_iUnion.mpr
        ⟨i, ⟨eI.symm u.1, Finset.mem_map_of_mem eI.symm.toEmbedding u.2⟩, ?_⟩)
      change eF.symm (M.targetCoord i ⟨eI (eI.symm u.1), _⟩) = j'
      have hu' : (⟨eI (eI.symm u.1), mem_remainCoords_of_mem_map_symm
          (Finset.mem_map_of_mem eI.symm.toEmbedding u.2)⟩ : M.remainCoords i) = u :=
        Subtype.ext (eI.apply_symm_apply u.1)
      rw [hu', hu, eF.symm_apply_apply]
    simp [M.new_eq m (eF j') hj]

@[simp]
theorem reindex_initialCode (M : MergeConvertibleCode F ιI ιF k ζ) (eI : ιI' ≃ ιI)
    (eF : ιF' ≃ ιF) : (M.reindex eI eF).initialCode = M.initialCode.reindex eI := (rfl)
@[simp]
theorem reindex_finalCode (M : MergeConvertibleCode F ιI ιF k ζ) (eI : ιI' ≃ ιI)
    (eF : ιF' ≃ ιF) : (M.reindex eI eF).finalCode = M.finalCode.reindex eF := (rfl)
@[simp]
theorem readAccessCost_reindex (M : MergeConvertibleCode F ιI ιF k ζ) (eI : ιI' ≃ ιI)
    (eF : ιF' ≃ ιF) : (M.reindex eI eF).readAccessCost = M.readAccessCost := by
  simp [readAccessCost_def, reindex]
@[simp]
theorem writeAccessCost_reindex [Fintype ιF] [Fintype ιF']
    (M : MergeConvertibleCode F ιI ιF k ζ) (eI : ιI' ≃ ιI) (eF : ιF' ≃ ιF) :
    (M.reindex eI eF).writeAccessCost = M.writeAccessCost := by
  simp [writeAccessCost_def, reindex, Fintype.card_congr eF]
@[simp]
theorem accessCost_reindex [Fintype ιF] [Fintype ιF']
    (M : MergeConvertibleCode F ιI ιF k ζ) (eI : ιI' ≃ ιI) (eF : ιF' ≃ ιF) :
    (M.reindex eI eF).accessCost = M.accessCost := by
  rw [accessCost_def, readAccessCost_reindex, writeAccessCost_reindex, accessCost_def]

end MergeConvertibleCode

section DefaultMerge

variable {F ιI ιF : Type*} [Nonempty F] [Fintype ιI] {k ζ : ℕ}

/-- Baseline merge-regime convertible code reading `Finset.univ` of every initial codeword
(`readAccessCost = ζ * Fintype.card ιI`), keeping `∅` remaining coordinates
(`writeAccessCost = Fintype.card ιF`), and reconstructing `m` via `CI.encode.symm`. -/
noncomputable def defaultMergeConvertibleCode (CI : EncodedCode F ιI k)
    (CF : EncodedCode F ιF (ζ * k)) : MergeConvertibleCode F ιI ιF k ζ where
  initialCode := CI
  finalCode := CF
  readCoords _ := Finset.univ
  remainCoords _ := ∅
  targetCoord _ :=
    ⟨fun u ↦ (Finset.notMem_empty u.1 u.2).elim, fun u _ _ ↦ (Finset.notMem_empty u.1 u.2).elim⟩
  pairwiseDisjoint_target _ _ _ :=
    Set.disjoint_left.mpr fun _ ⟨u, _⟩ _ ↦ Finset.notMem_empty u.1 u.2
  reconstructNew r j :=
    CF.codeword (mergeSliceEquiv.symm fun i ↦
      @dite _ ((fun a ↦ r i ⟨a, Finset.mem_univ a⟩) ∈ CI.carrier) (Classical.propDecidable _)
        (fun h ↦ CI.encode.symm ⟨fun a ↦ r i ⟨a, Finset.mem_univ a⟩, h⟩)
        (fun _ _ ↦ Classical.arbitrary F)) j
  remain_eq _ _ u := (Finset.notMem_empty u.1 u.2).elim
  new_eq m j _ := by
    have hslice : (fun i : Fin ζ ↦
        @dite _ ((fun a ↦ CI.codeword (mergeSlice m i) a) ∈ CI.carrier)
          (Classical.propDecidable _)
          (fun h ↦ CI.encode.symm ⟨fun a ↦ CI.codeword (mergeSlice m i) a, h⟩)
          (fun _ _ ↦ Classical.arbitrary F)) = mergeSlice m := by
      ext i b; have hmem := CI.codeword_mem (mergeSlice m i)
      simp only [hmem, ↓reduceDIte]; exact congrFun (CI.encode_symm_codeword (mergeSlice m i)) b
    rw [hslice, mergeSliceEquiv_symm_mergeSlice]

@[simp]
theorem defaultMergeConvertibleCode_initialCode (CI : EncodedCode F ιI k)
    (CF : EncodedCode F ιF (ζ * k)) : (defaultMergeConvertibleCode CI CF).initialCode = CI := (rfl)
@[simp]
theorem defaultMergeConvertibleCode_finalCode (CI : EncodedCode F ιI k)
    (CF : EncodedCode F ιF (ζ * k)) : (defaultMergeConvertibleCode CI CF).finalCode = CF := (rfl)
@[simp]
theorem readAccessCost_defaultMergeConvertibleCode (CI : EncodedCode F ιI k)
    (CF : EncodedCode F ιF (ζ * k)) :
    (defaultMergeConvertibleCode CI CF).readAccessCost = ζ * Fintype.card ιI := by
  simp [MergeConvertibleCode.readAccessCost_def, defaultMergeConvertibleCode]
@[simp]
theorem writeAccessCost_defaultMergeConvertibleCode [Fintype ιF] (CI : EncodedCode F ιI k)
    (CF : EncodedCode F ιF (ζ * k)) :
    (defaultMergeConvertibleCode CI CF).writeAccessCost = Fintype.card ιF := by
  simp [MergeConvertibleCode.writeAccessCost_def, defaultMergeConvertibleCode]
@[simp]
theorem accessCost_defaultMergeConvertibleCode [Fintype ιF] (CI : EncodedCode F ιI k)
    (CF : EncodedCode F ιF (ζ * k)) :
    (defaultMergeConvertibleCode CI CF).accessCost = ζ * Fintype.card ιI + Fintype.card ιF := by
  rw [MergeConvertibleCode.accessCost_def, readAccessCost_defaultMergeConvertibleCode,
    writeAccessCost_defaultMergeConvertibleCode]

end DefaultMerge

/-- A **linear merge-regime `[n^I, k; n^F, ζ * k]` convertible code** over a semiring `F`,
bundling `initialCode : LinearEncodedCode F ιI k` and `finalCode : LinearEncodedCode F ιF (ζ * k)`
with a merge-regime conversion procedure. -/
structure LinearMergeConvertibleCode (F : Type*) [Semiring F] (ιI ιF : Type*) (k ζ : ℕ) where
  /-- Initial `[n^I, k]` linear encoded code. -/
  initialCode : LinearEncodedCode F ιI k
  /-- Final `[n^F, ζ * k]` linear encoded code. -/
  finalCode : LinearEncodedCode F ιF (ζ * k)
  /-- Accessed coordinate subset `A_i ⊆ ιI` read from the `i`-th initial codeword. -/
  readCoords : Fin ζ → Finset ιI
  /-- Remaining coordinate subset `U_i ⊆ ιI` preserved from the `i`-th initial codeword. -/
  remainCoords : Fin ζ → Finset ιI
  /-- Injective map `T : U_i ↪ ιF` placing remaining symbols into final coordinates. -/
  targetCoord : ∀ i : Fin ζ, remainCoords i ↪ ιF
  /-- Remaining symbols from distinct initial codewords occupy disjoint final coordinates. -/
  pairwiseDisjoint_target :
    Pairwise fun i₁ i₂ ↦ Disjoint (Set.range (targetCoord i₁)) (Set.range (targetCoord i₂))
  /-- Reconstruction map computing each new final coordinate from accessed initial symbols. -/
  reconstructNew : (∀ i : Fin ζ, readCoords i → F) → ιF → F
  /-- Every remaining symbol `targetCoord i u` equals the `u`-th symbol of initial codeword `i`. -/
  remain_eq : ∀ (m : Fin (ζ * k) → F) (i : Fin ζ) (u : remainCoords i),
    finalCode.codeword m (targetCoord i u) = initialCode.codeword (mergeSlice m i) u.1
  /-- Every new final coordinate is reconstructed by `reconstructNew` from accessed symbols. -/
  new_eq : ∀ (m : Fin (ζ * k) → F) (j : ιF),
    j ∉ (⋃ i, Set.range (targetCoord i)) →
      finalCode.codeword m j =
        reconstructNew (fun i a ↦ initialCode.codeword (mergeSlice m i) a.1) j

namespace LinearMergeConvertibleCode

section Semiring

variable {F : Type*} [Semiring F] {ιI ιF : Type*} {k ζ : ℕ}

/-- Forget linearity of `initialCode` and `finalCode` to obtain a `MergeConvertibleCode`. -/
def toMergeConvertibleCode (L : LinearMergeConvertibleCode F ιI ιF k ζ) :
    MergeConvertibleCode F ιI ιF k ζ where
  initialCode := L.initialCode.toEncodedCode
  finalCode := L.finalCode.toEncodedCode
  readCoords := L.readCoords
  remainCoords := L.remainCoords
  targetCoord := L.targetCoord
  pairwiseDisjoint_target := L.pairwiseDisjoint_target
  reconstructNew := L.reconstructNew
  remain_eq := L.remain_eq
  new_eq := L.new_eq

/-- Coercion from `LinearMergeConvertibleCode` to `MergeConvertibleCode`. -/
instance instCoeMergeConvertibleCode :
    Coe (LinearMergeConvertibleCode F ιI ιF k ζ) (MergeConvertibleCode F ιI ιF k ζ) :=
  ⟨toMergeConvertibleCode⟩

@[simp]
theorem toMergeConvertibleCode_initialCode (L : LinearMergeConvertibleCode F ιI ιF k ζ) :
    L.toMergeConvertibleCode.initialCode = L.initialCode.toEncodedCode := (rfl)
@[simp]
theorem toMergeConvertibleCode_finalCode (L : LinearMergeConvertibleCode F ιI ιF k ζ) :
    L.toMergeConvertibleCode.finalCode = L.finalCode.toEncodedCode := (rfl)
/-- Read access cost of a linear merge-regime convertible code. -/
def readAccessCost (L : LinearMergeConvertibleCode F ιI ιF k ζ) : ℕ :=
  L.toMergeConvertibleCode.readAccessCost
/-- Explicit sum formula for `LinearMergeConvertibleCode.readAccessCost`. -/
theorem readAccessCost_def (L : LinearMergeConvertibleCode F ιI ιF k ζ) :
    L.readAccessCost = ∑ i, (L.readCoords i).card := (rfl)
/-- Write access cost of a linear merge-regime convertible code. -/
def writeAccessCost [Fintype ιF] (L : LinearMergeConvertibleCode F ιI ιF k ζ) : ℕ :=
  L.toMergeConvertibleCode.writeAccessCost
/-- Explicit formula for `LinearMergeConvertibleCode.writeAccessCost`. -/
theorem writeAccessCost_def [Fintype ιF] (L : LinearMergeConvertibleCode F ιI ιF k ζ) :
    L.writeAccessCost = Fintype.card ιF - ∑ i, (L.remainCoords i).card := (rfl)
/-- Total access cost of a linear merge-regime convertible code. -/
def accessCost [Fintype ιF] (L : LinearMergeConvertibleCode F ιI ιF k ζ) : ℕ :=
  L.toMergeConvertibleCode.accessCost
/-- Explicit formula for `LinearMergeConvertibleCode.accessCost`. -/
theorem accessCost_def [Fintype ιF] (L : LinearMergeConvertibleCode F ιI ιF k ζ) :
    L.accessCost = L.readAccessCost + L.writeAccessCost := (rfl)
@[simp]
theorem readAccessCost_toMergeConvertibleCode (L : LinearMergeConvertibleCode F ιI ιF k ζ) :
    L.toMergeConvertibleCode.readAccessCost = L.readAccessCost := (rfl)
@[simp]
theorem writeAccessCost_toMergeConvertibleCode [Fintype ιF]
    (L : LinearMergeConvertibleCode F ιI ιF k ζ) :
    L.toMergeConvertibleCode.writeAccessCost = L.writeAccessCost := (rfl)
@[simp]
theorem accessCost_toMergeConvertibleCode [Fintype ιF]
    (L : LinearMergeConvertibleCode F ιI ιF k ζ) :
    L.toMergeConvertibleCode.accessCost = L.accessCost := (rfl)

end Semiring

section Field

variable {F : Type*} [Field F] {ιI ιF ιI' ιF' : Type*} {k ζ : ℕ}

/-- Relabel initial and final coordinates of `L` along `eI : ιI' ≃ ιI` and `eF : ιF' ≃ ιF`. -/
noncomputable def reindex (L : LinearMergeConvertibleCode F ιI ιF k ζ) (eI : ιI' ≃ ιI)
    (eF : ιF' ≃ ιF) : LinearMergeConvertibleCode F ιI' ιF' k ζ where
  initialCode := L.initialCode.reindex eI
  finalCode := L.finalCode.reindex eF
  readCoords := (L.toMergeConvertibleCode.reindex eI eF).readCoords
  remainCoords := (L.toMergeConvertibleCode.reindex eI eF).remainCoords
  targetCoord := (L.toMergeConvertibleCode.reindex eI eF).targetCoord
  pairwiseDisjoint_target := (L.toMergeConvertibleCode.reindex eI eF).pairwiseDisjoint_target
  reconstructNew := (L.toMergeConvertibleCode.reindex eI eF).reconstructNew
  remain_eq m i u := (L.toMergeConvertibleCode.reindex eI eF).remain_eq m i u
  new_eq m j hj := (L.toMergeConvertibleCode.reindex eI eF).new_eq m j hj

@[simp]
theorem reindex_initialCode (L : LinearMergeConvertibleCode F ιI ιF k ζ)
    (eI : ιI' ≃ ιI) (eF : ιF' ≃ ιF) :
    (L.reindex eI eF).initialCode = L.initialCode.reindex eI := (rfl)
@[simp]
theorem reindex_finalCode (L : LinearMergeConvertibleCode F ιI ιF k ζ)
    (eI : ιI' ≃ ιI) (eF : ιF' ≃ ιF) :
    (L.reindex eI eF).finalCode = L.finalCode.reindex eF := (rfl)
@[simp]
theorem toMergeConvertibleCode_reindex (L : LinearMergeConvertibleCode F ιI ιF k ζ)
    (eI : ιI' ≃ ιI) (eF : ιF' ≃ ιF) :
    (L.reindex eI eF).toMergeConvertibleCode = L.toMergeConvertibleCode.reindex eI eF := by
  simp only [toMergeConvertibleCode, reindex, LinearEncodedCode.toEncodedCode_reindex]; rfl
@[simp]
theorem readAccessCost_reindex (L : LinearMergeConvertibleCode F ιI ιF k ζ)
    (eI : ιI' ≃ ιI) (eF : ιF' ≃ ιF) : (L.reindex eI eF).readAccessCost = L.readAccessCost := by
  rw [← readAccessCost_toMergeConvertibleCode, toMergeConvertibleCode_reindex,
    MergeConvertibleCode.readAccessCost_reindex, readAccessCost_toMergeConvertibleCode]
@[simp]
theorem writeAccessCost_reindex [Fintype ιF] [Fintype ιF']
    (L : LinearMergeConvertibleCode F ιI ιF k ζ) (eI : ιI' ≃ ιI) (eF : ιF' ≃ ιF) :
    (L.reindex eI eF).writeAccessCost = L.writeAccessCost := by
  rw [← writeAccessCost_toMergeConvertibleCode, toMergeConvertibleCode_reindex,
    MergeConvertibleCode.writeAccessCost_reindex, writeAccessCost_toMergeConvertibleCode]
@[simp]
theorem accessCost_reindex [Fintype ιF] [Fintype ιF']
    (L : LinearMergeConvertibleCode F ιI ιF k ζ) (eI : ιI' ≃ ιI) (eF : ιF' ≃ ιF) :
    (L.reindex eI eF).accessCost = L.accessCost := by
  rw [← accessCost_toMergeConvertibleCode, toMergeConvertibleCode_reindex,
    MergeConvertibleCode.accessCost_reindex, accessCost_toMergeConvertibleCode]

end Field

end LinearMergeConvertibleCode

/-- Baseline linear merge-regime convertible code between `LI` and `LF` on finite `ιI`. -/
noncomputable def defaultLinearMergeConvertibleCode {F ιI ιF : Type*} [Semiring F] [Fintype ιI]
    {k ζ : ℕ} (LI : LinearEncodedCode F ιI k) (LF : LinearEncodedCode F ιF (ζ * k)) :
    LinearMergeConvertibleCode F ιI ιF k ζ where
  initialCode := LI
  finalCode := LF
  readCoords := (defaultMergeConvertibleCode LI.toEncodedCode LF.toEncodedCode).readCoords
  remainCoords := (defaultMergeConvertibleCode LI.toEncodedCode LF.toEncodedCode).remainCoords
  targetCoord := (defaultMergeConvertibleCode LI.toEncodedCode LF.toEncodedCode).targetCoord
  pairwiseDisjoint_target :=
    (defaultMergeConvertibleCode LI.toEncodedCode LF.toEncodedCode).pairwiseDisjoint_target
  reconstructNew := (defaultMergeConvertibleCode LI.toEncodedCode LF.toEncodedCode).reconstructNew
  remain_eq := (defaultMergeConvertibleCode LI.toEncodedCode LF.toEncodedCode).remain_eq
  new_eq := (defaultMergeConvertibleCode LI.toEncodedCode LF.toEncodedCode).new_eq

@[simp]
theorem toMergeConvertibleCode_defaultLinearMergeConvertibleCode {F ιI ιF : Type*} [Semiring F]
    [Fintype ιI] {k ζ : ℕ} (LI : LinearEncodedCode F ιI k) (LF : LinearEncodedCode F ιF (ζ * k)) :
    (defaultLinearMergeConvertibleCode LI LF).toMergeConvertibleCode =
      defaultMergeConvertibleCode LI.toEncodedCode LF.toEncodedCode := (rfl)

end MergeRegime

/-! ### MDS convertible codes, LRCCs, optimal LRCCs, and optimal access cost -/

section ConvertibleCodePredicates

universe u v

/-- A finite-alphabet code `C : Set (ι → F)` is a **nonlinear `(n, k)` Maximum Distance Separable
(MDS) code** (`IsNonlinearMDS`, `n = Fintype.card ι`) if `1 ≤ k ≤ n`, `Nat.card C = (#F) ^ k`,
and `C.hammingMinDist = n - k + 1`. -/
def IsNonlinearMDS {F ι : Type*} [Fintype F] [DecidableEq F] [Fintype ι] (C : Set (ι → F))
    (k : ℕ) : Prop :=
  1 ≤ k ∧ k ≤ Fintype.card ι ∧ Nat.card C = (Fintype.card F) ^ k ∧
    C.hammingMinDist = Fintype.card ι - k + 1
/-- Defining conjunction for `IsNonlinearMDS`. -/
theorem isNonlinearMDS_def {F ι : Type*} [Fintype F] [DecidableEq F] [Fintype ι]
    (C : Set (ι → F)) (k : ℕ) :
    IsNonlinearMDS C k ↔
      1 ≤ k ∧ k ≤ Fintype.card ι ∧ Nat.card C = (Fintype.card F) ^ k ∧
        C.hammingMinDist = Fintype.card ι - k + 1 := Iff.rfl
@[grind =]
theorem isNonlinearMDS_iff {F ι : Type*} [Fintype F] [DecidableEq F] [Fintype ι]
    {C : Set (ι → F)} {k : ℕ} :
    IsNonlinearMDS C k ↔
      1 ≤ k ∧ k ≤ Fintype.card ι ∧ Nat.card C = (Fintype.card F) ^ k ∧
        C.hammingMinDist = Fintype.card ι - k + 1 := Iff.rfl

@[simp, grind =]
theorem isNonlinearMDS_coe_linearCode_iff {F ι : Type*} [Field F] [Fintype F] [DecidableEq F]
    [Fintype ι] {C : LinearCode F ι} {k : ℕ} (hdim : Module.finrank F C = k) :
    IsNonlinearMDS (C : Set (ι → F)) k ↔ IsMDS C := by
  classical
  have hcard : Nat.card (C : Set (ι → F)) = (Fintype.card F) ^ k := by
    change Nat.card ↥C = (Fintype.card F) ^ k
    rw [Nat.card_eq_fintype_card, Module.card_eq_pow_finrank (K := F) (V := C), hdim]
  have hkn : k ≤ Fintype.card ι := by
    rw [← hdim]; simpa only [Module.finrank_fintype_fun_eq_card] using Submodule.finrank_le C
  rw [isNonlinearMDS_def, isMDS_def, hdim, hcard]
  refine ⟨fun ⟨hk, _, _, _⟩ ↦ ⟨fun hbot ↦ ?_, by omega⟩, fun ⟨hbot, _⟩ ↦ ?_⟩
  · rw [hbot, finrank_bot] at hdim; omega
  · refine ⟨?_, hkn, rfl, by omega⟩
    rw [← hdim]; exact Nat.pos_of_ne_zero fun h0 ↦ hbot (Submodule.finrank_eq_zero.mp h0)

@[simp]
theorem isNonlinearMDS_arrowCongr_symm_refl_iff {F ι ι' : Type*} [Fintype F] [DecidableEq F]
    [Fintype ι] [Fintype ι'] {C : Set (ι → F)} {k : ℕ} (e : ι' ≃ ι) :
    IsNonlinearMDS (Equiv.arrowCongr e.symm (Equiv.refl F) '' C) k ↔ IsNonlinearMDS C k := by
  rw [isNonlinearMDS_def, isNonlinearMDS_def, Fintype.card_congr e,
    Nat.card_image_of_injective (Equiv.arrowCongr e.symm (Equiv.refl F)).injective,
    hammingMinDist_arrowCongr_symm_refl]
@[scoped simp]
theorem isLRC_arrowCongr_symm_refl_iff {F ι ι' : Type*} [Fintype F] [Fintype ι] [Fintype ι']
    {C : Set (ι → F)} {k r : ℕ} (e : ι' ≃ ι) :
    IsLRC (Equiv.arrowCongr e.symm (Equiv.refl F) '' C) k r ↔ IsLRC C k r := by
  rw [isLRC_def, isLRC_def, Fintype.card_congr e,
    Nat.card_image_of_injective (Equiv.arrowCongr e.symm (Equiv.refl F)).injective,
    hasLocality_arrowCongr_iff]
@[scoped simp]
theorem isOptimalLRC_arrowCongr_symm_refl_iff {F ι ι' : Type*} [Fintype F] [DecidableEq F]
    [Fintype ι] [Fintype ι'] {C : Set (ι → F)} {k r : ℕ} (e : ι' ≃ ι) :
    IsOptimalLRC (Equiv.arrowCongr e.symm (Equiv.refl F) '' C) k r ↔ IsOptimalLRC C k r := by
  rw [isOptimalLRC_def, isOptimalLRC_def, isLRC_arrowCongr_symm_refl_iff, Fintype.card_congr e,
    hammingMinDist_arrowCongr_symm_refl]

private lemma coe_reindex_eq_arrowCongr {F ι ι' : Type*} [Field F] (C : LinearCode F ι)
    (e : ι' ≃ ι) :
    (TauCeti.reindex C e : Set (ι' → F)) =
      Equiv.arrowCongr e.symm (Equiv.refl F) '' (C : Set (ι → F)) := by
  ext y; simp only [SetLike.mem_coe, TauCeti.mem_reindex, Set.mem_image]
  exact ⟨fun ⟨x, hx, hxy⟩ ↦ ⟨x, hx, funext hxy⟩, fun ⟨x, hx, hxy⟩ ↦ ⟨x, hx, congrFun hxy⟩⟩

@[scoped simp]
theorem isLinearLRC_reindex_iff {F ι ι' : Type*} [Field F] [Fintype ι] [Fintype ι']
    {C : LinearCode F ι} {k r : ℕ} (e : ι' ≃ ι) :
    IsLinearLRC (TauCeti.reindex C e) k r ↔ IsLinearLRC C k r := by
  rw [isLinearLRC_def, isLinearLRC_def, Fintype.card_congr e, finrank_reindex,
    coe_reindex_eq_arrowCongr, hasLocality_arrowCongr_iff]
@[scoped simp]
theorem isOptimalLinearLRC_reindex_iff {F ι ι' : Type*} [Field F] [DecidableEq F]
    [Fintype ι] [Fintype ι'] {C : LinearCode F ι} {k r : ℕ} (e : ι' ≃ ι) :
    IsOptimalLinearLRC (TauCeti.reindex C e) k r ↔ IsOptimalLinearLRC C k r := by
  rw [isOptimalLinearLRC_def, isOptimalLinearLRC_def, isLinearLRC_reindex_iff,
    Fintype.card_congr e, hammingMinDist_reindex]

namespace MergeConvertibleCode

section NonlinearPredicates

variable {F ιI ιF ιI' ιF' : Type*} [Fintype F] [Fintype ιI] [Fintype ιF] {k ζ rI rF : ℕ}

/-- `M` is an **`(n^I, k, rI; n^F, ζ * k, rF)` locally repairable convertible code (LRCC)** if
`2 ≤ ζ`, `IsLRC M.initialCode.carrier k rI`, and `IsLRC M.finalCode.carrier (ζ * k) rF`. -/
def IsLRCC (M : MergeConvertibleCode F ιI ιF k ζ) (rI rF : ℕ) : Prop :=
  2 ≤ ζ ∧ IsLRC M.initialCode.carrier k rI ∧ IsLRC M.finalCode.carrier (ζ * k) rF
/-- Defining conjunction for `MergeConvertibleCode.IsLRCC`. -/
theorem isLRCC_def (M : MergeConvertibleCode F ιI ιF k ζ) (rI rF : ℕ) :
    M.IsLRCC rI rF ↔
      2 ≤ ζ ∧ IsLRC M.initialCode.carrier k rI ∧ IsLRC M.finalCode.carrier (ζ * k) rF := Iff.rfl
@[grind =]
theorem isLRCC_iff {M : MergeConvertibleCode F ιI ιF k ζ} :
    M.IsLRCC rI rF ↔
      2 ≤ ζ ∧ IsLRC M.initialCode.carrier k rI ∧ IsLRC M.finalCode.carrier (ζ * k) rF := Iff.rfl
@[simp]
theorem reindex_isLRCC_iff [Fintype ιI'] [Fintype ιF']
    (M : MergeConvertibleCode F ιI ιF k ζ) (eI : ιI' ≃ ιI) (eF : ιF' ≃ ιF) :
    (M.reindex eI eF).IsLRCC rI rF ↔ M.IsLRCC rI rF := by simp [isLRCC_def]

section DecidableAlphabet

variable [DecidableEq F]

/-- `M` is an **`(n^I, k; n^F, ζ * k)` MDS convertible code** if `2 ≤ ζ` and both initial and
final codes satisfy `IsNonlinearMDS`. -/
def IsMDSConvertible (M : MergeConvertibleCode F ιI ιF k ζ) : Prop :=
  2 ≤ ζ ∧ IsNonlinearMDS M.initialCode.carrier k ∧ IsNonlinearMDS M.finalCode.carrier (ζ * k)
/-- Defining conjunction for `MergeConvertibleCode.IsMDSConvertible`. -/
theorem isMDSConvertible_def (M : MergeConvertibleCode F ιI ιF k ζ) :
    M.IsMDSConvertible ↔
      2 ≤ ζ ∧ IsNonlinearMDS M.initialCode.carrier k ∧
        IsNonlinearMDS M.finalCode.carrier (ζ * k) := Iff.rfl
@[grind =]
theorem isMDSConvertible_iff {M : MergeConvertibleCode F ιI ιF k ζ} :
    M.IsMDSConvertible ↔
      2 ≤ ζ ∧ IsNonlinearMDS M.initialCode.carrier k ∧
        IsNonlinearMDS M.finalCode.carrier (ζ * k) := Iff.rfl

/-- `M` is an **`(n^I, k, rI; n^F, ζ * k, rF)` optimal LRCC** if `2 ≤ ζ` and both initial and
final codes satisfy `IsOptimalLRC`. -/
def IsOptimalLRCC (M : MergeConvertibleCode F ιI ιF k ζ) (rI rF : ℕ) : Prop :=
  2 ≤ ζ ∧ IsOptimalLRC M.initialCode.carrier k rI ∧ IsOptimalLRC M.finalCode.carrier (ζ * k) rF
/-- Defining conjunction for `MergeConvertibleCode.IsOptimalLRCC`. -/
theorem isOptimalLRCC_def (M : MergeConvertibleCode F ιI ιF k ζ) (rI rF : ℕ) :
    M.IsOptimalLRCC rI rF ↔
      2 ≤ ζ ∧ IsOptimalLRC M.initialCode.carrier k rI ∧
        IsOptimalLRC M.finalCode.carrier (ζ * k) rF := Iff.rfl
@[grind =]
theorem isOptimalLRCC_iff {M : MergeConvertibleCode F ιI ιF k ζ} :
    M.IsOptimalLRCC rI rF ↔
      2 ≤ ζ ∧ IsOptimalLRC M.initialCode.carrier k rI ∧
        IsOptimalLRC M.finalCode.carrier (ζ * k) rF := Iff.rfl

/-- Every optimal LRCC is an LRCC with the same locality parameters. -/
theorem IsOptimalLRCC.isLRCC {M : MergeConvertibleCode F ιI ιF k ζ}
    (h : M.IsOptimalLRCC rI rF) : M.IsLRCC rI rF := by
  rw [isOptimalLRCC_def, isOptimalLRC_def, isOptimalLRC_def] at h; exact ⟨h.1, h.2.1.1, h.2.2.1⟩
@[simp]
theorem reindex_isMDSConvertible_iff [Fintype ιI'] [Fintype ιF']
    (M : MergeConvertibleCode F ιI ιF k ζ) (eI : ιI' ≃ ιI) (eF : ιF' ≃ ιF) :
    (M.reindex eI eF).IsMDSConvertible ↔ M.IsMDSConvertible := by simp [isMDSConvertible_def]
@[simp]
theorem reindex_isOptimalLRCC_iff [Fintype ιI'] [Fintype ιF']
    (M : MergeConvertibleCode F ιI ιF k ζ) (eI : ιI' ≃ ιI) (eF : ιF' ≃ ιF) :
    (M.reindex eI eF).IsOptimalLRCC rI rF ↔ M.IsOptimalLRCC rI rF := by simp [isOptimalLRCC_def]

end DecidableAlphabet

end NonlinearPredicates

section OptimalAccessCost

variable {F : Type u} {ιI ιF ιI' ιF' : Type v} [Fintype F] [DecidableEq F]
  [Fintype ιI] [Fintype ιF] {k ζ rI rF : ℕ}

/-- `M` has **optimal MDS access cost** if it is an MDS convertible code minimizing `accessCost`
among all `(n^I, k; n^F, ζ * k)` MDS convertible codes over `F`. -/
def HasOptimalMDSAccessCost (M : MergeConvertibleCode F ιI ιF k ζ) : Prop :=
  M.IsMDSConvertible ∧
    ∀ (ιI' ιF' : Type v) [Fintype ιI'] [Fintype ιF'] (M' : MergeConvertibleCode F ιI' ιF' k ζ),
      Fintype.card ιI' = Fintype.card ιI → Fintype.card ιF' = Fintype.card ιF →
        M'.IsMDSConvertible → M.accessCost ≤ M'.accessCost
/-- Defining conjunction for `MergeConvertibleCode.HasOptimalMDSAccessCost`. -/
theorem hasOptimalMDSAccessCost_def (M : MergeConvertibleCode F ιI ιF k ζ) :
    M.HasOptimalMDSAccessCost ↔
      M.IsMDSConvertible ∧
        ∀ (ιI' ιF' : Type v) [Fintype ιI'] [Fintype ιF'] (M' : MergeConvertibleCode F ιI' ιF' k ζ),
          Fintype.card ιI' = Fintype.card ιI → Fintype.card ιF' = Fintype.card ιF →
            M'.IsMDSConvertible → M.accessCost ≤ M'.accessCost := Iff.rfl

/-- Same-coordinate characterization of `HasOptimalMDSAccessCost`. -/
theorem hasOptimalMDSAccessCost_iff_forall_same_coords (M : MergeConvertibleCode F ιI ιF k ζ) :
    M.HasOptimalMDSAccessCost ↔
      M.IsMDSConvertible ∧ ∀ M' : MergeConvertibleCode F ιI ιF k ζ,
        M'.IsMDSConvertible → M.accessCost ≤ M'.accessCost := by
  rw [hasOptimalMDSAccessCost_def]
  refine and_congr_right fun _ ↦ ⟨fun h M' hM' ↦ h ιI ιF M' rfl rfl hM',
    fun h ιI' ιF' _ _ M' hnI hnF hM' ↦ ?_⟩
  simpa using h (M'.reindex (Fintype.equivOfCardEq hnI.symm) (Fintype.equivOfCardEq hnF.symm))
    (by simpa using hM')

/-- `M` has **optimal LRCC access cost** for localities `(rI, rF)` if it is an optimal LRCC
minimizing `accessCost` among all `(n^I, k, rI; n^F, ζ * k, rF)` optimal LRCCs over `F`. -/
def HasOptimalLRCCAccessCost (M : MergeConvertibleCode F ιI ιF k ζ) (rI rF : ℕ) : Prop :=
  M.IsOptimalLRCC rI rF ∧
    ∀ (ιI' ιF' : Type v) [Fintype ιI'] [Fintype ιF'] (M' : MergeConvertibleCode F ιI' ιF' k ζ),
      Fintype.card ιI' = Fintype.card ιI → Fintype.card ιF' = Fintype.card ιF →
        M'.IsOptimalLRCC rI rF → M.accessCost ≤ M'.accessCost
/-- Defining conjunction for `MergeConvertibleCode.HasOptimalLRCCAccessCost`. -/
theorem hasOptimalLRCCAccessCost_def (M : MergeConvertibleCode F ιI ιF k ζ) (rI rF : ℕ) :
    M.HasOptimalLRCCAccessCost rI rF ↔
      M.IsOptimalLRCC rI rF ∧
        ∀ (ιI' ιF' : Type v) [Fintype ιI'] [Fintype ιF'] (M' : MergeConvertibleCode F ιI' ιF' k ζ),
          Fintype.card ιI' = Fintype.card ιI → Fintype.card ιF' = Fintype.card ιF →
            M'.IsOptimalLRCC rI rF → M.accessCost ≤ M'.accessCost := Iff.rfl

/-- Same-coordinate characterization of `HasOptimalLRCCAccessCost`. -/
theorem hasOptimalLRCCAccessCost_iff_forall_same_coords (M : MergeConvertibleCode F ιI ιF k ζ) :
    M.HasOptimalLRCCAccessCost rI rF ↔
      M.IsOptimalLRCC rI rF ∧ ∀ M' : MergeConvertibleCode F ιI ιF k ζ,
        M'.IsOptimalLRCC rI rF → M.accessCost ≤ M'.accessCost := by
  rw [hasOptimalLRCCAccessCost_def]
  refine and_congr_right fun _ ↦ ⟨fun h M' hM' ↦ h ιI ιF M' rfl rfl hM',
    fun h ιI' ιF' _ _ M' hnI hnF hM' ↦ ?_⟩
  simpa using h (M'.reindex (Fintype.equivOfCardEq hnI.symm) (Fintype.equivOfCardEq hnF.symm))
    (by simpa using hM')

@[simp]
theorem reindex_hasOptimalMDSAccessCost_iff [Fintype ιI'] [Fintype ιF']
    (M : MergeConvertibleCode F ιI ιF k ζ) (eI : ιI' ≃ ιI) (eF : ιF' ≃ ιF) :
    (M.reindex eI eF).HasOptimalMDSAccessCost ↔ M.HasOptimalMDSAccessCost := by
  simp [hasOptimalMDSAccessCost_def, Fintype.card_congr eI, Fintype.card_congr eF]
@[simp]
theorem reindex_hasOptimalLRCCAccessCost_iff [Fintype ιI'] [Fintype ιF']
    (M : MergeConvertibleCode F ιI ιF k ζ) (eI : ιI' ≃ ιI) (eF : ιF' ≃ ιF) :
    (M.reindex eI eF).HasOptimalLRCCAccessCost rI rF ↔ M.HasOptimalLRCCAccessCost rI rF := by
  simp [hasOptimalLRCCAccessCost_def, Fintype.card_congr eI, Fintype.card_congr eF]

end OptimalAccessCost

end MergeConvertibleCode

namespace LinearMergeConvertibleCode

section LinearPredicates

variable {F ιI ιF ιI' ιF' : Type*} [Field F] [Fintype ιI] [Fintype ιF] {k ζ rI rF : ℕ}

/-- `L` is a **linear `[n^I, k, rI; n^F, ζ * k, rF]` LRCC** if `2 ≤ ζ`, `IsLinearLRC` holds for
`L.initialCode.code` with `(k, rI)`, and `IsLinearLRC` holds for `L.finalCode.code` with
`(ζ * k, rF)`. -/
def IsLRCC (L : LinearMergeConvertibleCode F ιI ιF k ζ) (rI rF : ℕ) : Prop :=
  2 ≤ ζ ∧ IsLinearLRC L.initialCode.code k rI ∧ IsLinearLRC L.finalCode.code (ζ * k) rF
/-- Defining conjunction for `LinearMergeConvertibleCode.IsLRCC`. -/
theorem isLRCC_def (L : LinearMergeConvertibleCode F ιI ιF k ζ) (rI rF : ℕ) :
    L.IsLRCC rI rF ↔
      2 ≤ ζ ∧ IsLinearLRC L.initialCode.code k rI ∧ IsLinearLRC L.finalCode.code (ζ * k) rF :=
  Iff.rfl
@[grind =]
theorem isLRCC_iff {L : LinearMergeConvertibleCode F ιI ιF k ζ} :
    L.IsLRCC rI rF ↔
      2 ≤ ζ ∧ IsLinearLRC L.initialCode.code k rI ∧ IsLinearLRC L.finalCode.code (ζ * k) rF :=
  Iff.rfl
@[simp, grind =]
theorem toMergeConvertibleCode_isLRCC_iff [Fintype F]
    (L : LinearMergeConvertibleCode F ιI ιF k ζ) :
    L.toMergeConvertibleCode.IsLRCC rI rF ↔ L.IsLRCC rI rF := by
  simp [MergeConvertibleCode.isLRCC_def, isLRCC_def]
@[simp]
theorem reindex_isLRCC_iff [Fintype ιI'] [Fintype ιF']
    (L : LinearMergeConvertibleCode F ιI ιF k ζ) (eI : ιI' ≃ ιI) (eF : ιF' ≃ ιF) :
    (L.reindex eI eF).IsLRCC rI rF ↔ L.IsLRCC rI rF := by simp [isLRCC_def]

section DecidableField

variable [DecidableEq F]

/-- `L` is a **linear MDS convertible code** if `2 ≤ ζ` and both initial and final linear codes
satisfy `IsMDS`. -/
def IsMDSConvertible (L : LinearMergeConvertibleCode F ιI ιF k ζ) : Prop :=
  2 ≤ ζ ∧ IsMDS L.initialCode.code ∧ IsMDS L.finalCode.code
/-- Defining conjunction for `LinearMergeConvertibleCode.IsMDSConvertible`. -/
theorem isMDSConvertible_def (L : LinearMergeConvertibleCode F ιI ιF k ζ) :
    L.IsMDSConvertible ↔ 2 ≤ ζ ∧ IsMDS L.initialCode.code ∧ IsMDS L.finalCode.code := Iff.rfl
@[grind =]
theorem isMDSConvertible_iff {L : LinearMergeConvertibleCode F ιI ιF k ζ} :
    L.IsMDSConvertible ↔ 2 ≤ ζ ∧ IsMDS L.initialCode.code ∧ IsMDS L.finalCode.code := Iff.rfl
@[simp, grind =]
theorem toMergeConvertibleCode_isMDSConvertible_iff [Fintype F]
    (L : LinearMergeConvertibleCode F ιI ιF k ζ) :
    L.toMergeConvertibleCode.IsMDSConvertible ↔ L.IsMDSConvertible := by
  rw [MergeConvertibleCode.isMDSConvertible_def, isMDSConvertible_def,
    toMergeConvertibleCode_initialCode, toMergeConvertibleCode_finalCode,
    LinearEncodedCode.toEncodedCode_carrier, LinearEncodedCode.toEncodedCode_carrier,
    isNonlinearMDS_coe_linearCode_iff L.initialCode.finrank_code,
    isNonlinearMDS_coe_linearCode_iff L.finalCode.finrank_code]

/-- `L` is an **optimal linear `[n^I, k, rI; n^F, ζ * k, rF]` LRCC** if `2 ≤ ζ` and both initial
and final linear codes satisfy `IsOptimalLinearLRC`. -/
def IsOptimalLRCC (L : LinearMergeConvertibleCode F ιI ιF k ζ) (rI rF : ℕ) : Prop :=
  2 ≤ ζ ∧ IsOptimalLinearLRC L.initialCode.code k rI ∧
    IsOptimalLinearLRC L.finalCode.code (ζ * k) rF
/-- Defining conjunction for `LinearMergeConvertibleCode.IsOptimalLRCC`. -/
theorem isOptimalLRCC_def (L : LinearMergeConvertibleCode F ιI ιF k ζ) (rI rF : ℕ) :
    L.IsOptimalLRCC rI rF ↔
      2 ≤ ζ ∧ IsOptimalLinearLRC L.initialCode.code k rI ∧
        IsOptimalLinearLRC L.finalCode.code (ζ * k) rF := Iff.rfl
@[grind =]
theorem isOptimalLRCC_iff {L : LinearMergeConvertibleCode F ιI ιF k ζ} :
    L.IsOptimalLRCC rI rF ↔
      2 ≤ ζ ∧ IsOptimalLinearLRC L.initialCode.code k rI ∧
        IsOptimalLinearLRC L.finalCode.code (ζ * k) rF := Iff.rfl
@[simp, grind =]
theorem toMergeConvertibleCode_isOptimalLRCC_iff [Fintype F]
    (L : LinearMergeConvertibleCode F ιI ιF k ζ) :
    L.toMergeConvertibleCode.IsOptimalLRCC rI rF ↔ L.IsOptimalLRCC rI rF := by
  simp [MergeConvertibleCode.isOptimalLRCC_def, isOptimalLRCC_def]
@[simp]
theorem reindex_isMDSConvertible_iff [Fintype ιI'] [Fintype ιF']
    (L : LinearMergeConvertibleCode F ιI ιF k ζ) (eI : ιI' ≃ ιI) (eF : ιF' ≃ ιF) :
    (L.reindex eI eF).IsMDSConvertible ↔ L.IsMDSConvertible := by simp [isMDSConvertible_def]
@[simp]
theorem reindex_isOptimalLRCC_iff [Fintype ιI'] [Fintype ιF']
    (L : LinearMergeConvertibleCode F ιI ιF k ζ) (eI : ιI' ≃ ιI) (eF : ιF' ≃ ιF) :
    (L.reindex eI eF).IsOptimalLRCC rI rF ↔ L.IsOptimalLRCC rI rF := by simp [isOptimalLRCC_def]

end DecidableField

end LinearPredicates

end LinearMergeConvertibleCode

end ConvertibleCodePredicates

/-! ### Concrete non-MDS optimal LRCC witness over `ZMod 7` -/

section ConcreteWitness

local instance instFactPrimeSevenDefs : Fact (Nat.Prime 7) := ⟨by decide⟩

private lemma mem_zmodSevenGoodBlock_of_unit (u : (ZMod 7)ˣ) :
    ∃ t : Fin 2, (u : ZMod 7) ∈ zmodSevenGoodBlock t := by
  suffices ∀ x : ZMod 7, x ≠ 0 →
      x ∈ ({1, 2, 4} : Finset (ZMod 7)) ∨ x ∈ ({3, 6, 5} : Finset (ZMod 7)) by
    rcases this (u : ZMod 7) (Units.ne_zero u) with h0 | h1
    · exact ⟨0, by rwa [zmodSevenGoodBlock_def]⟩
    · exact ⟨1, by rwa [zmodSevenGoodBlock_def]⟩
  decide

/-- Intended-domain non-vacuity and strict-separation witness: over `ZMod 7`, Tamo–Barg evaluation
codes with `g(X) = X ^ 3` on `(ZMod 7)ˣ` yield a genuine `[6, 2, 2; 6, 2 * 2, 2]` optimal linear
LRCC that is strictly **not** MDS convertible (`d(C^F) = 2 < 6 - 4 + 1 = 3`). -/
theorem exists_isOptimalLRCC_and_not_isMDSConvertible_zmod_seven :
    ∃ L : LinearMergeConvertibleCode (ZMod 7) (ZMod 7)ˣ (ZMod 7)ˣ 2 2,
      L.IsOptimalLRCC 2 2 ∧ ¬ L.IsMDSConvertible := by
  let CI := tamoBargCode (Units.val : (ZMod 7)ˣ → ZMod 7) 1 (Polynomial.X ^ 3) 1 2
  let CF := tamoBargCode (Units.val : (ZMod 7)ˣ → ZMod 7) 1 (Polynomial.X ^ 3) 2 2
  have hoptI : IsOptimalLinearLRC CI 2 2 := by
    simpa only [one_mul] using
      isOptimalLinearLRC_tamoBargCode (m := 2) (k := 1) (r := 2) (by omega) (by omega) (by omega)
        isGoodPoly_X_pow_three_zmod_seven Units.val_injective mem_zmodSevenGoodBlock_of_unit
        (by decide) 1
  have hoptF : IsOptimalLinearLRC CF 4 2 := isOptimalLinearLRC_tamoBargCode_zmod_seven
  have hdimI : Module.finrank (ZMod 7) CI = 2 := by
    rw [isOptimalLinearLRC_def, isLinearLRC_def] at hoptI; exact hoptI.1.2.2.2.1
  have hdimF : Module.finrank (ZMod 7) CF = 2 * 2 := by
    rw [isOptimalLinearLRC_def, isLinearLRC_def] at hoptF; exact hoptF.1.2.2.2.1
  let LI : LinearEncodedCode (ZMod 7) (ZMod 7)ˣ 2 := LinearEncodedCode.ofFinrankEq CI hdimI
  let LF : LinearEncodedCode (ZMod 7) (ZMod 7)ˣ (2 * 2) := LinearEncodedCode.ofFinrankEq CF hdimF
  refine ⟨defaultLinearMergeConvertibleCode LI LF, ⟨by omega, hoptI, hoptF⟩, fun hmds ↦ ?_⟩
  rw [LinearMergeConvertibleCode.isMDSConvertible_def] at hmds
  have hdist_mds := hmds.2.2.hammingMinDist_eq
  have hdist_tb : (CF : Set ((ZMod 7)ˣ → ZMod 7)).hammingMinDist = 2 := by
    have h := hammingMinDist_tamoBargCode (m := 2) (k := 2) (r := 2) (by omega) (by omega) le_rfl
      isGoodPoly_X_pow_three_zmod_seven Units.val_injective mem_zmodSevenGoodBlock_of_unit
      (by decide) (1 : (ZMod 7)ˣ → (ZMod 7)ˣ)
    have hcard : Fintype.card (ZMod 7)ˣ = 6 := by decide
    rwa [hcard] at h
  have hcard : Fintype.card (ZMod 7)ˣ = 6 := by decide
  change (CF : Set ((ZMod 7)ˣ → ZMod 7)).hammingMinDist =
    Fintype.card (ZMod 7)ˣ - Module.finrank (ZMod 7) CF + 1 at hdist_mds
  rw [hdist_tb, hcard, hdimF] at hdist_mds; omega

end ConcreteWitness

end Papers.arxiv_2308_06802
