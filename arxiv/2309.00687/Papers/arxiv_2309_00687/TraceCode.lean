module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Márton Erdélyi, Pál Hegedűs, Sándor Z.
   Kiss, Gábor P. Nagy, "On Linear Codes with Random Multiplier Vectors and the Maximum Trace
   Dimension Property", arXiv:2309.00687 (v1), https://arxiv.org/abs/2309.00687v1. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Coding.ReedSolomon
public import PaperLib.InformationTheory.GeneralizedHammingWeight.Hierarchy
public import Mathlib.RingTheory.Trace.Basic

/-!
# Trace Codes, Subfield Subcodes, Delsarte Duality, and Maximum Trace Dimension

This module formalizes the foundational coding-theoretic constructions and characterizations from
Sections 1–3 of M. Erdélyi, P. Hegedűs, S. Z. Kiss, and G. P. Nagy,
*On Linear Codes with Random Multiplier Vectors and the Maximum Trace Dimension Property*
(`arXiv:2309.00687v1`).

For a field extension $E / F$ and a coordinate index type $\iota$, we define:
* the coordinatewise algebra trace map $\mathrm{Tr}_{E/F} : (\iota \to E) \to (\iota \to F)$
  (`wordTraceMap`) and the trace code $\mathrm{Tr}(C) \le (\iota \to F)$ (`traceCode`) of an
  $E$-linear code $C \le (\iota \to E)$;
* the coordinatewise scalar-extension map $(\iota \to F) \to (\iota \to E)$ (`wordEmbedMap`) and
  the subfield subcode $C|_F = C \cap F^\iota$ (`subfieldSubcode`);
* the coordinatewise unit rescaling equivalence (`multiplierMap`) and multiplier code $C_{\bm{a}}$
  (`multiplierCode`) associated to a multiplier vector $\bm{a} : \iota \to E^\times$, together
  with dimension, minimum distance, Euclidean dual $(C_{\bm{a}})^\perp = (C^\perp)_{\bm{a}^{-1}}$,
  and Generalized Reed–Solomon specialization $\mathrm{GRS}_k(\bm{x}, \bm{a}) =
  (\mathrm{RS}_k(\bm{x}))_{\bm{a}}$;
* the trace dimension upper bound $\dim_F(\mathrm{Tr}(C)) \le [E : F] \dim_E(C)$
  (`finrank_traceCode_le`), the maximum trace dimension predicate (`HasMaxTraceDim`), and
  Delsarte's theorem $\mathrm{Tr}(C)^\perp = (C^\perp)|_F$ (`euclideanDual_traceCode`) for finite
  separable extensions;
* alternant codes $\mathcal{A}_k(\bm{x}, \bm{a}) = (\mathrm{GRS}_k(\bm{x}, \bm{a})^\perp)|_F =
  \mathrm{Tr}(\mathrm{GRS}_k(\bm{x}, \bm{a}))^\perp$ (`alternantCode`), their dimension lower bound
  $\dim_F(\mathcal{A}_k(\bm{x}, \bm{a})) \ge n - mk$, and the characterization of minimal alternant
  dimension $n - mk$ via the maximum trace dimension property of $\mathrm{GRS}_k(\bm{x}, \bm{a})$;
* coordinate support and generalized Hamming weight invariance under multiplier vectors, the four
  equivalent characterizations of maximum trace dimension (`hasMaxTraceDim_tfae`), the generalized
  Hamming weight lower bound $d_i(C) \ge i [E : F]$
  (`mul_le_generalizedHammingWeight_of_hasMaxTraceDim`) and its converse conjecture
  (`MaxTraceDimConverseConjecture`), and the proportion $P_C$ of multiplier vectors yielding
  maximum trace dimension (`maxTraceDimProb`).

## Main declarations

* `Papers.arxiv_2309_00687.wordTraceMap`, `Papers.arxiv_2309_00687.traceCode`:
  coordinatewise trace map and trace code $\mathrm{Tr}(C)$.
* `Papers.arxiv_2309_00687.wordEmbedMap`, `Papers.arxiv_2309_00687.subfieldSubcode`:
  coordinatewise subfield embedding and subfield subcode $C|_F$.
* `Papers.arxiv_2309_00687.multiplierMap`, `Papers.arxiv_2309_00687.multiplierCode`,
  `Papers.arxiv_2309_00687.euclideanDual_multiplierCode`:
  multiplier codes $C_{\bm{a}}$ and contragredient duality $(C_{\bm{a}})^\perp =
  (C^\perp)_{\bm{a}^{-1}}$.
* `Papers.arxiv_2309_00687.finrank_traceCode_le`, `Papers.arxiv_2309_00687.HasMaxTraceDim`:
  trace dimension bound $\dim_F(\mathrm{Tr}(C)) \le [E : F] \dim_E(C)$ and the maximum trace
  dimension predicate.
* `Papers.arxiv_2309_00687.euclideanDual_traceCode`,
  `Papers.arxiv_2309_00687.subfieldSubcode_eq_euclideanDual_traceCode_euclideanDual`,
  `Papers.arxiv_2309_00687.subfieldSubcode_multiplierCode_inv_euclideanDual`:
  Delsarte's theorem $\mathrm{Tr}(C)^\perp = (C^\perp)|_F$ and its multiplier-dual specialization.
* `Papers.arxiv_2309_00687.card_sub_mul_le_finrank_subfieldSubcode`,
  `Papers.arxiv_2309_00687.hammingMinDist_le_hammingMinDist_subfieldSubcode`:
  dimension and minimum distance bounds for subfield subcodes.
* `Papers.arxiv_2309_00687.alternantCode`,
  `Papers.arxiv_2309_00687.alternantCode_eq_euclideanDual_traceCode_grsCode`,
  `Papers.arxiv_2309_00687.card_sub_mul_le_finrank_alternantCode`,
  `Papers.arxiv_2309_00687.finrank_alternantCode_eq_card_sub_mul_iff`:
  alternant codes $\mathcal{A}_k(\bm{x}, \bm{a})$ and their dimension theory.
* `Papers.arxiv_2309_00687.traceKernel`, `Papers.arxiv_2309_00687.hasMaxTraceDim_tfae`:
  four-way equivalence characterizing maximum trace dimension.
* `Papers.arxiv_2309_00687.mul_le_generalizedHammingWeight_of_hasMaxTraceDim`,
  `Papers.arxiv_2309_00687.MaxTraceDimConverseConjecture`:
  necessary condition $d_i(C) \ge i [E : F]$ for the existence of a maximum-trace-dimension
  multiplier and the authors' converse conjecture.
* `Papers.arxiv_2309_00687.maxTraceDimMultipliers`, `Papers.arxiv_2309_00687.maxTraceDimProb`:
  proportion $P_C$ of multiplier vectors $\bm{a} \in (E^\times)^\iota$ for which $C_{\bm{a}}$ has
  maximum trace dimension.

## Source correspondence

* Section 1 (`max_trace_dim_0809.tex`, lines 88–108): `traceCode`, `multiplierCode`,
  `HasMaxTraceDim`, `maxTraceDimProb`.
* Section 2 (`max_trace_dim_0809.tex`, lines 147–190): `subfieldSubcode`, `finrank_traceCode_le`,
  `euclideanDual_traceCode`, `card_sub_mul_le_finrank_subfieldSubcode`,
  `hammingMinDist_le_hammingMinDist_subfieldSubcode`, `alternantCode`,
  `card_sub_mul_le_finrank_alternantCode`.
* Section 3 (`max_trace_dim_0809.tex`, lines 194–241, 306, 385):
  `subcodeSupport_multiplierCode`, `generalizedHammingWeight_multiplierCode`,
  `finrank_le_ncard_subcodeSupport`, `hasMaxTraceDim_tfae` (Lemma 1),
  `mul_le_generalizedHammingWeight_of_hasMaxTraceDim` (Lemma 2),
  `MaxTraceDimConverseConjecture`, `maxTraceDimProb_eq_zero_of_card_lt`,
  `subfieldSubcode_multiplierCode_inv_euclideanDual`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Matrix Submodule TauCeti

namespace Papers.arxiv_2309_00687

/-! ### Coordinatewise trace map, trace code, subfield subcode, and multiplier code -/

section BasicConstructions

/-- Coordinatewise algebra trace map $(\iota \to E) \to_F (\iota \to F)$ sending a word $x$ to
$i \mapsto \mathrm{Tr}_{E/F}(x_i)$. -/
def wordTraceMap (F E ι : Type*) [CommRing F] [CommRing E] [Algebra F E] :
    (ι → E) →ₗ[F] (ι → F) where
  toFun x i := Algebra.trace F E (x i)
  map_add' x y := by ext i; simp
  map_smul' c x := by ext i; simp

/-- Defining equation for `wordTraceMap`. -/
theorem wordTraceMap_def (F E ι : Type*) [CommRing F] [CommRing E] [Algebra F E] (x : ι → E) :
    wordTraceMap F E ι x = fun i ↦ Algebra.trace F E (x i) :=
  (rfl)

/-- Coordinate evaluation of `wordTraceMap`. -/
@[simp, grind =]
theorem wordTraceMap_apply (F E ι : Type*) [CommRing F] [CommRing E] [Algebra F E]
    (x : ι → E) (i : ι) :
    wordTraceMap F E ι x i = Algebra.trace F E (x i) :=
  (rfl)

/-- The **trace code** $\mathrm{Tr}_{E/F}(C) \le (\iota \to F)$ of an $E$-linear code
$C \le (\iota \to E)$, defined as the image of $C$ (viewed as an $F$-submodule) under the
coordinatewise trace map `wordTraceMap F E ι`. -/
def traceCode (F : Type*) {E ι : Type*} [Field F] [Field E] [Algebra F E]
    (C : LinearCode E ι) : LinearCode F ι :=
  (C.restrictScalars F).map (wordTraceMap F E ι)

/-- Defining equation for `traceCode`. -/
theorem traceCode_def (F : Type*) {E ι : Type*} [Field F] [Field E] [Algebra F E]
    (C : LinearCode E ι) :
    traceCode F C = (C.restrictScalars F).map (wordTraceMap F E ι) :=
  (rfl)

/-- A word $y : \iota \to F$ belongs to $\mathrm{Tr}_{E/F}(C)$ if and only if $y$ is the
coordinatewise trace of some codeword $x \in C$. -/
@[simp, grind =]
theorem mem_traceCode {F E ι : Type*} [Field F] [Field E] [Algebra F E]
    {C : LinearCode E ι} {y : ι → F} :
    y ∈ traceCode F C ↔ ∃ x ∈ C, wordTraceMap F E ι x = y :=
  Iff.rfl

/-- Taking the trace code is monotone with respect to subcode inclusion. -/
@[gcongr]
theorem traceCode_mono (F : Type*) {E ι : Type*} [Field F] [Field E] [Algebra F E]
    {C D : LinearCode E ι} (h : C ≤ D) :
    traceCode F C ≤ traceCode F D :=
  Submodule.map_mono (Submodule.restrictScalars_mono F h)

/-- The trace code of the zero code is the zero code. -/
@[simp, grind =]
theorem traceCode_bot (F E ι : Type*) [Field F] [Field E] [Algebra F E] :
    traceCode F (⊥ : LinearCode E ι) = ⊥ := by
  simp [traceCode_def]

/-- Coordinatewise scalar-extension linear map $(\iota \to F) \to_F (\iota \to E)$ sending a word
$x : \iota \to F$ to $i \mapsto \mathrm{algebraMap}_{F,E}(x_i)$. -/
def wordEmbedMap (F E ι : Type*) [CommSemiring F] [CommSemiring E] [Algebra F E] :
    (ι → F) →ₗ[F] (ι → E) where
  toFun x i := algebraMap F E (x i)
  map_add' x y := by ext i; simp
  map_smul' c x := by ext i; simp [Algebra.smul_def]

/-- Defining equation for `wordEmbedMap`. -/
theorem wordEmbedMap_def (F E ι : Type*) [CommSemiring F] [CommSemiring E] [Algebra F E]
    (x : ι → F) :
    wordEmbedMap F E ι x = fun i ↦ algebraMap F E (x i) :=
  (rfl)

/-- Coordinate evaluation of `wordEmbedMap`. -/
@[simp, grind =]
theorem wordEmbedMap_apply (F E ι : Type*) [CommSemiring F] [CommSemiring E] [Algebra F E]
    (x : ι → F) (i : ι) :
    wordEmbedMap F E ι x i = algebraMap F E (x i) :=
  (rfl)

/-- Over a field extension $E / F$, the coordinatewise embedding `wordEmbedMap F E ι` is
injective. -/
theorem wordEmbedMap_injective (F E ι : Type*) [Field F] [Field E] [Algebra F E] :
    Function.Injective (wordEmbedMap F E ι) := by
  intro x y hxy
  ext i
  exact (algebraMap F E).injective (congrFun hxy i)

/-- Over a field extension $E / F$, `wordEmbedMap F E ι` preserves Hamming weight. -/
@[simp]
theorem hammingNorm_wordEmbedMap (F E ι : Type*) [Field F] [Field E] [Algebra F E]
    [Fintype ι] [DecidableEq F] [DecidableEq E] (x : ι → F) :
    hammingNorm (wordEmbedMap F E ι x) = hammingNorm x :=
  hammingNorm_comp (fun _ ↦ algebraMap F E)
    (fun _ ↦ (algebraMap F E).injective) (fun _ ↦ map_zero _)

/-- Over a field extension $E / F$, `wordEmbedMap F E ι` preserves Hamming distance. -/
@[simp]
theorem hammingDist_wordEmbedMap (F E ι : Type*) [Field F] [Field E] [Algebra F E]
    [Fintype ι] [DecidableEq F] [DecidableEq E] (x y : ι → F) :
    hammingDist (wordEmbedMap F E ι x) (wordEmbedMap F E ι y) = hammingDist x y :=
  hammingDist_comp (fun _ ↦ algebraMap F E)
    (fun _ ↦ (algebraMap F E).injective)

/-- The **subfield subcode** (or **restricted code**) $C|_F = C \cap F^\iota \le (\iota \to F)$ of
an $E$-linear code $C \le (\iota \to E)$, defined as the preimage of $C$ under the coordinatewise
embedding `wordEmbedMap F E ι`. -/
def subfieldSubcode (F : Type*) {E ι : Type*} [Field F] [Field E] [Algebra F E]
    (C : LinearCode E ι) : LinearCode F ι :=
  (C.restrictScalars F).comap (wordEmbedMap F E ι)

/-- Defining equation for `subfieldSubcode`. -/
theorem subfieldSubcode_def (F : Type*) {E ι : Type*} [Field F] [Field E] [Algebra F E]
    (C : LinearCode E ι) :
    subfieldSubcode F C = (C.restrictScalars F).comap (wordEmbedMap F E ι) :=
  (rfl)

/-- A word $x : \iota \to F$ belongs to the subfield subcode $C|_F$ if and only if its
coordinatewise image in $\iota \to E$ belongs to $C$. -/
@[simp, grind =]
theorem mem_subfieldSubcode {F E ι : Type*} [Field F] [Field E] [Algebra F E]
    {C : LinearCode E ι} {x : ι → F} :
    x ∈ subfieldSubcode F C ↔ (fun i ↦ algebraMap F E (x i)) ∈ C :=
  Iff.rfl

/-- Taking the subfield subcode is monotone with respect to subcode inclusion. -/
@[gcongr]
theorem subfieldSubcode_mono (F : Type*) {E ι : Type*} [Field F] [Field E] [Algebra F E]
    {C D : LinearCode E ι} (h : C ≤ D) :
    subfieldSubcode F C ≤ subfieldSubcode F D :=
  Submodule.comap_mono (Submodule.restrictScalars_mono F h)

/-- The subfield subcode of the zero code is the zero code. -/
@[simp, grind =]
theorem subfieldSubcode_bot (F E ι : Type*) [Field F] [Field E] [Algebra F E] :
    subfieldSubcode F (⊥ : LinearCode E ι) = ⊥ := by
  refine (Submodule.eq_bot_iff _).mpr fun x hx ↦ ?_
  rw [mem_subfieldSubcode, Submodule.mem_bot] at hx
  ext i
  exact (algebraMap F E).injective (by simpa using congrFun hx i)

/-- The subfield subcode of the full ambient word space is the full subfield word space. -/
@[simp, grind =]
theorem subfieldSubcode_top (F E ι : Type*) [Field F] [Field E] [Algebra F E] :
    subfieldSubcode F (⊤ : LinearCode E ι) = ⊤ := by
  ext x
  simp

/-- Coordinatewise diagonal multiplier equivalence $(\iota \to E) \simeq_E (\iota \to E)$ attached
to a multiplier vector $\bm{a} : \iota \to E^\times$, defined as
`TauCeti.monomialEquiv a (Equiv.refl ι)`. -/
def multiplierMap {E ι : Type*} [CommSemiring E] (a : ι → Eˣ) :
    (ι → E) ≃ₗ[E] (ι → E) :=
  TauCeti.monomialEquiv a (Equiv.refl ι)

/-- Defining equation for `multiplierMap`. -/
theorem multiplierMap_def {E ι : Type*} [CommSemiring E] (a : ι → Eˣ) :
    multiplierMap a = TauCeti.monomialEquiv a (Equiv.refl ι) :=
  (rfl)

/-- Coordinate evaluation of `multiplierMap`: `(multiplierMap a x) i = a i * x i`. -/
@[simp, grind =]
theorem multiplierMap_apply {E ι : Type*} [CommSemiring E] (a : ι → Eˣ) (x : ι → E) (i : ι) :
    multiplierMap a x i = (a i : E) * x i := by
  simp [multiplierMap_def]

/-- The inverse of `multiplierMap a` is `multiplierMap a⁻¹`. -/
@[simp, grind =]
theorem multiplierMap_symm {E ι : Type*} [CommSemiring E] (a : ι → Eˣ) :
    (multiplierMap a).symm = multiplierMap a⁻¹ := by
  ext x i
  simp [multiplierMap_def]

/-- At the unit multiplier vector `1`, `multiplierMap 1` is the identity linear equivalence. -/
@[simp, grind =]
theorem multiplierMap_one (E ι : Type*) [CommSemiring E] :
    multiplierMap (1 : ι → Eˣ) = LinearEquiv.refl E (ι → E) := by
  ext x i
  simp

/-- Multiplying multiplier vectors corresponds to composing their `multiplierMap` equivalences. -/
theorem multiplierMap_mul {E ι : Type*} [CommSemiring E] (a b : ι → Eˣ) :
    multiplierMap (a * b) = (multiplierMap a).trans (multiplierMap b) := by
  ext x i
  simp only [multiplierMap_apply, Pi.mul_apply, Units.val_mul, LinearEquiv.trans_apply]
  ring

/-- The **multiplier code** $C_{\bm{a}} = \{(a_i x_i)_{i \in \iota} \mid x \in C\}$ obtained from a
linear code $C \le (\iota \to E)$ by coordinatewise rescaling along a multiplier vector
$\bm{a} : \iota \to E^\times$. -/
def multiplierCode {E ι : Type*} [Field E] (C : LinearCode E ι) (a : ι → Eˣ) :
    LinearCode E ι :=
  C.map (multiplierMap a).toLinearMap

/-- Defining equation for `multiplierCode`. -/
theorem multiplierCode_def {E ι : Type*} [Field E] (C : LinearCode E ι) (a : ι → Eˣ) :
    multiplierCode C a = C.map (multiplierMap a).toLinearMap :=
  (rfl)

/-- A word $y : \iota \to E$ belongs to $C_{\bm{a}}$ if and only if $y = (a_i x_i)_{i \in \iota}$
for some codeword $x \in C$. -/
@[simp, grind =]
theorem mem_multiplierCode {E ι : Type*} [Field E] {C : LinearCode E ι} {a : ι → Eˣ}
    {y : ι → E} :
    y ∈ multiplierCode C a ↔ ∃ x ∈ C, (fun i ↦ (a i : E) * x i) = y := by
  rw [multiplierCode_def, Submodule.mem_map]
  refine exists_congr fun x ↦ and_congr_right fun _ ↦ ?_
  simp [funext_iff]

/-- Inverse-rescaling membership criterion for `multiplierCode C a`. -/
theorem mem_multiplierCode_iff_inv {E ι : Type*} [Field E] {C : LinearCode E ι} {a : ι → Eˣ}
    {y : ι → E} :
    y ∈ multiplierCode C a ↔ (fun i ↦ (↑(a i)⁻¹ : E) * y i) ∈ C := by
  rw [multiplierCode_def, Submodule.mem_map_equiv, multiplierMap_symm]
  have h : multiplierMap a⁻¹ y = fun i ↦ (↑(a i)⁻¹ : E) * y i := by
    ext i
    simp
  rw [h]

/-- Rescaling by the trivial multiplier vector `1` leaves a linear code unchanged. -/
@[simp, grind =]
theorem multiplierCode_one {E ι : Type*} [Field E] (C : LinearCode E ι) :
    multiplierCode C 1 = C := by
  simp [multiplierCode_def]

/-- Successive coordinate rescalings multiply the multiplier vectors:
$(C_{\bm{a}})_{\bm{b}} = C_{\bm{a}\bm{b}}$. -/
@[simp, grind =]
theorem multiplierCode_mul {E ι : Type*} [Field E] (C : LinearCode E ι) (a b : ι → Eˣ) :
    multiplierCode (multiplierCode C a) b = multiplierCode C (a * b) := by
  ext y
  rw [multiplierCode_def, multiplierCode_def, multiplierCode_def, Submodule.mem_map_equiv,
    Submodule.mem_map_equiv, Submodule.mem_map_equiv, multiplierMap_symm, multiplierMap_symm,
    multiplierMap_symm, ← LinearEquiv.trans_apply, ← multiplierMap_mul, mul_comm, mul_inv]

/-- Rescaling by $\bm{a}$ and then by $\bm{a}^{-1}$ recovers the original code $C$. -/
theorem multiplierCode_inv_cancel {E ι : Type*} [Field E] (C : LinearCode E ι) (a : ι → Eˣ) :
    multiplierCode (multiplierCode C a) a⁻¹ = C := by
  rw [multiplierCode_mul, mul_inv_cancel, multiplierCode_one]

/-- The multiplier code of the zero code is the zero code. -/
@[simp, grind =]
theorem multiplierCode_bot {E ι : Type*} [Field E] (a : ι → Eˣ) :
    multiplierCode (⊥ : LinearCode E ι) a = ⊥ := by
  simp [multiplierCode_def]

/-- `multiplierCode` is monotone in the underlying linear code. -/
@[gcongr]
theorem multiplierCode_mono {E ι : Type*} [Field E] {C D : LinearCode E ι} (a : ι → Eˣ)
    (h : C ≤ D) :
    multiplierCode C a ≤ multiplierCode D a :=
  Submodule.map_mono h

/-- Every linear code $C$ is monomially equivalent to its multiplier code $C_{\bm{a}}$. -/
theorem isMonomialEquivalent_multiplierCode {E ι : Type*} [Field E]
    (C : LinearCode E ι) (a : ι → Eˣ) :
    TauCeti.IsMonomialEquivalent C (multiplierCode C a) :=
  TauCeti.isMonomialEquivalent_iff.mpr ⟨a, Equiv.refl ι, rfl⟩

/-- Multiplier rescaling preserves the dimension of a linear code:
$\dim_E(C_{\bm{a}}) = \dim_E(C)$. -/
@[simp]
theorem finrank_multiplierCode {E ι : Type*} [Field E] (C : LinearCode E ι) (a : ι → Eˣ) :
    Module.finrank E (multiplierCode C a) = Module.finrank E C :=
  (isMonomialEquivalent_multiplierCode C a).finrank_eq.symm

/-- Multiplier rescaling preserves the minimum Hamming distance of a linear code:
$d(C_{\bm{a}}) = d(C)$. -/
@[simp, grind =]
theorem hammingMinDist_multiplierCode {E ι : Type*} [Field E] [Fintype ι] [DecidableEq E]
    (C : LinearCode E ι) (a : ι → Eˣ) :
    (multiplierCode C a : Set (ι → E)).hammingMinDist = (C : Set (ι → E)).hammingMinDist :=
  (isMonomialEquivalent_multiplierCode C a).hammingMinDist_eq.symm

/-- The Euclidean dual of a multiplier code is the multiplier code of the Euclidean dual with
inverse multiplier vector: $(C_{\bm{a}})^\perp = (C^\perp)_{\bm{a}^{-1}}$. -/
@[simp, grind =]
theorem euclideanDual_multiplierCode {E ι : Type*} [Field E] [Fintype ι]
    (C : LinearCode E ι) (a : ι → Eˣ) :
    (multiplierCode C a).euclideanDual = multiplierCode C.euclideanDual a⁻¹ :=
  TauCeti.euclideanDual_map_monomialEquiv a (Equiv.refl ι) C

/-- Every Generalized Reed–Solomon code $\mathrm{GRS}_k(\alpha, \bm{a})$ is the multiplier code of
the standard Reed–Solomon code $\mathrm{RS}_k(\alpha)$ with multiplier vector $\bm{a}$. -/
theorem grsCode_eq_multiplierCode_reedSolomonCode {E ι : Type*} [Field E]
    (α : ι → E) (a : ι → Eˣ) (k : ℕ) :
    TauCeti.grsCode α a k = multiplierCode (TauCeti.reedSolomonCode α k) a :=
  TauCeti.grsCode_eq_map_reedSolomonCode α a k

end BasicConstructions

/-! ### Trace dimension bound, maximum trace dimension, Delsarte's theorem, and alternant codes -/

section TraceDimensionAndDelsarte

/-- Helper $F$-linear equivalence identifying `C.restrictScalars F` with `C` viewed as an
$F$-module via `IsScalarTower F E C`. -/
private def restrictScalarsLinearEquiv (F : Type*) {E ι : Type*} [Field F] [Field E] [Algebra F E]
    (C : LinearCode E ι) :
    C.restrictScalars F ≃ₗ[F] C where
  toFun x := ⟨x.1, x.2⟩
  invFun x := ⟨x.1, x.2⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

/-- The $F$-dimension of a linear code $C \le (\iota \to E)$ restricted to $F$-scalars equals
$[E : F] \cdot \dim_E(C)$. -/
theorem finrank_restrictScalars (F : Type*) {E ι : Type*} [Field F] [Field E] [Algebra F E]
    (C : LinearCode E ι) :
    Module.finrank F (C.restrictScalars F) = Module.finrank F E * Module.finrank E C :=
  (restrictScalarsLinearEquiv F C).finrank_eq.trans (Module.finrank_mul_finrank F E C).symm

/-- Rank-nullity identity for the restriction of `wordTraceMap F E ι` to a linear code $C$:
$\dim_F(\mathrm{Tr}(C)) + \dim_F(\ker(\mathrm{Tr}|_C)) = [E : F] \dim_E(C)$. -/
private theorem finrank_traceCode_add_finrank_ker (F : Type*) {E ι : Type*}
    [Field F] [Field E] [Algebra F E] [FiniteDimensional F E] [Finite ι]
    (C : LinearCode E ι) :
    Module.finrank F (traceCode F C) +
      Module.finrank F (LinearMap.ker ((wordTraceMap F E ι).comp (C.restrictScalars F).subtype)) =
      Module.finrank F E * Module.finrank E C := by
  have hrange : LinearMap.range ((wordTraceMap F E ι).comp (C.restrictScalars F).subtype) =
      traceCode F C := by
    ext y
    simp [traceCode_def]
  have hrn := LinearMap.finrank_range_add_finrank_ker
    ((wordTraceMap F E ι).comp (C.restrictScalars F).subtype)
  rw [hrange, finrank_restrictScalars] at hrn
  exact hrn

/-- **Trace dimension upper bound**: for any finite field extension $E / F$ and any $E$-linear code
$C \le (\iota \to E)$ on a finite coordinate set $\iota$,
$\dim_F(\mathrm{Tr}(C)) \le [E : F] \dim_E(C)$. -/
theorem finrank_traceCode_le (F : Type*) {E ι : Type*} [Field F] [Field E] [Algebra F E]
    [FiniteDimensional F E] [Finite ι] (C : LinearCode E ι) :
    Module.finrank F (traceCode F C) ≤ Module.finrank F E * Module.finrank E C := by
  have hrn := finrank_traceCode_add_finrank_ker F C
  omega

/-- A linear code $C \le (\iota \to E)$ over an extension field $E / F$ has **maximum trace
dimension** over $F$ when $\dim_F(\mathrm{Tr}(C)) = [E : F] \dim_E(C)$. -/
def HasMaxTraceDim (F : Type*) {E ι : Type*} [Field F] [Field E] [Algebra F E]
    (C : LinearCode E ι) : Prop :=
  Module.finrank F (traceCode F C) = Module.finrank F E * Module.finrank E C

/-- Defining equation for `HasMaxTraceDim`. -/
theorem hasMaxTraceDim_def (F : Type*) {E ι : Type*} [Field F] [Field E] [Algebra F E]
    (C : LinearCode E ι) :
    HasMaxTraceDim F C =
      (Module.finrank F (traceCode F C) = Module.finrank F E * Module.finrank E C) :=
  (rfl)

/-- Unfolding equivalence for `HasMaxTraceDim`. -/
@[simp, grind =]
theorem hasMaxTraceDim_iff {F E ι : Type*} [Field F] [Field E] [Algebra F E]
    {C : LinearCode E ι} :
    HasMaxTraceDim F C ↔
      Module.finrank F (traceCode F C) = Module.finrank F E * Module.finrank E C :=
  Iff.rfl

/-- Decidability of `HasMaxTraceDim F C`. -/
instance instDecidableHasMaxTraceDim (F : Type*) {E ι : Type*} [Field F] [Field E] [Algebra F E]
    (C : LinearCode E ι) : Decidable (HasMaxTraceDim F C) := by
  rw [hasMaxTraceDim_def]
  infer_instance

/-- The zero code always has maximum trace dimension. -/
theorem hasMaxTraceDim_bot (F E ι : Type*) [Field F] [Field E] [Algebra F E] :
    HasMaxTraceDim F (⊥ : LinearCode E ι) := by
  rw [hasMaxTraceDim_iff, traceCode_bot, finrank_bot, finrank_bot, mul_zero]

/-- If $C$ has maximum trace dimension over $F$, then $[E : F] \dim_E(C) \le |\iota|$. -/
theorem mul_finrank_le_card_of_hasMaxTraceDim {F E ι : Type*} [Field F] [Field E] [Algebra F E]
    [Fintype ι] {C : LinearCode E ι} (hC : HasMaxTraceDim F C) :
    Module.finrank F E * Module.finrank E C ≤ Fintype.card ι := by
  rw [← hC]
  simpa [Module.finrank_fintype_fun_eq_card] using Submodule.finrank_le (traceCode F C)

/-- Compatibility of the Euclidean dot product with the coordinatewise trace map and subfield
embedding: $\mathrm{Tr}(x) \cdot y = \mathrm{Tr}_{E/F}(x \cdot y)$ for all $x : \iota \to E$ and
$y : \iota \to F$. -/
theorem wordTraceMap_dotProduct (F E ι : Type*) [CommRing F] [CommRing E] [Algebra F E]
    [Fintype ι] (x : ι → E) (y : ι → F) :
    wordTraceMap F E ι x ⬝ᵥ y = Algebra.trace F E (x ⬝ᵥ wordEmbedMap F E ι y) := by
  simp only [dotProduct, wordTraceMap_apply, wordEmbedMap_apply, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [mul_comm (Algebra.trace F E (x i)) (y i), ← smul_eq_mul, ← LinearMap.map_smul,
    Algebra.smul_def, mul_comm]

/-- **Delsarte's Theorem**: for a finite separable field extension $E / F$ and an $E$-linear code
$C \le (\iota \to E)$ on a finite coordinate set $\iota$, the Euclidean dual of the trace code is
the subfield subcode of the Euclidean dual: $(\mathrm{Tr}(C))^\perp = (C^\perp)|_F$. -/
theorem euclideanDual_traceCode (F : Type*) {E ι : Type*} [Field F] [Field E] [Algebra F E]
    [FiniteDimensional F E] [Algebra.IsSeparable F E] [Fintype ι] (C : LinearCode E ι) :
    (traceCode F C).euclideanDual = subfieldSubcode F C.euclideanDual := by
  ext y
  rw [Submodule.mem_euclideanDual, mem_subfieldSubcode, Submodule.mem_euclideanDual]
  constructor
  · intro hy x hx
    apply (traceForm_nondegenerate F E).1
    intro a
    rw [Algebra.traceForm_apply]
    have hax : a • x ∈ C := C.smul_mem a hx
    have htr := hy (wordTraceMap F E ι (a • x)) ⟨a • x, hax, rfl⟩
    rw [wordTraceMap_dotProduct, smul_dotProduct, smul_eq_mul, mul_comm] at htr
    exact htr
  · rintro hy _ ⟨x, hx, rfl⟩
    rw [wordTraceMap_dotProduct]
    have h0 : x ⬝ᵥ wordEmbedMap F E ι y = 0 := hy x hx
    rw [h0, map_zero]

/-- Dual form of **Delsarte's Theorem**: the subfield subcode of $C$ is the Euclidean dual of the
trace code of $C^\perp$: $C|_F = (\mathrm{Tr}(C^\perp))^\perp$. -/
theorem subfieldSubcode_eq_euclideanDual_traceCode_euclideanDual (F : Type*) {E ι : Type*}
    [Field F] [Field E] [Algebra F E] [FiniteDimensional F E] [Algebra.IsSeparable F E]
    [Fintype ι] (C : LinearCode E ι) :
    subfieldSubcode F C = (traceCode F C.euclideanDual).euclideanDual := by
  rw [euclideanDual_traceCode, Submodule.euclideanDual_euclideanDual]

/-- Multiplier specialization of Delsarte's theorem:
$((C^\perp)_{\bm{a}^{-1}})|_F = ((C_{\bm{a}})^\perp)|_F = (\mathrm{Tr}(C_{\bm{a}}))^\perp$. -/
theorem subfieldSubcode_multiplierCode_inv_euclideanDual (F : Type*) {E ι : Type*}
    [Field F] [Field E] [Algebra F E] [FiniteDimensional F E] [Algebra.IsSeparable F E]
    [Fintype ι] (C : LinearCode E ι) (a : ι → Eˣ) :
    subfieldSubcode F (multiplierCode C.euclideanDual a⁻¹) =
      (traceCode F (multiplierCode C a)).euclideanDual := by
  rw [← euclideanDual_multiplierCode, euclideanDual_traceCode]

/-- Exact complementary dimension identity linking a subfield subcode $C|_F$ and the trace code of
$C^\perp$: $\dim_F(C|_F) + \dim_F(\mathrm{Tr}(C^\perp)) = |\iota|$. -/
theorem finrank_subfieldSubcode_add_finrank_traceCode_euclideanDual (F : Type*) {E ι : Type*}
    [Field F] [Field E] [Algebra F E] [FiniteDimensional F E] [Algebra.IsSeparable F E]
    [Fintype ι] (C : LinearCode E ι) :
    Module.finrank F (subfieldSubcode F C) + Module.finrank F (traceCode F C.euclideanDual) =
      Fintype.card ι := by
  rw [subfieldSubcode_eq_euclideanDual_traceCode_euclideanDual, add_comm,
    Submodule.finrank_add_finrank_euclideanDual]

/-- Subtraction-free subfield subcode dimension lower bound:
$|\iota| \le \dim_F(C|_F) + [E : F] (|\iota| - \dim_E(C))$. -/
theorem card_le_finrank_subfieldSubcode_add_mul (F : Type*) {E ι : Type*}
    [Field F] [Field E] [Algebra F E] [FiniteDimensional F E] [Algebra.IsSeparable F E]
    [Fintype ι] (C : LinearCode E ι) :
    Fintype.card ι ≤
      Module.finrank F (subfieldSubcode F C) +
        Module.finrank F E * (Fintype.card ι - Module.finrank E C) := by
  have hsum := finrank_subfieldSubcode_add_finrank_traceCode_euclideanDual F C
  have htr := finrank_traceCode_le F C.euclideanDual
  have hdual := Submodule.finrank_add_finrank_euclideanDual C
  have hdual_eq : Module.finrank E C.euclideanDual = Fintype.card ι - Module.finrank E C := by
    omega
  rw [hdual_eq] at htr
  omega

/-- **Subfield subcode dimension lower bound**:
$|\iota| - [E : F] (|\iota| - \dim_E(C)) \le \dim_F(C|_F)$. -/
theorem card_sub_mul_le_finrank_subfieldSubcode (F : Type*) {E ι : Type*}
    [Field F] [Field E] [Algebra F E] [FiniteDimensional F E] [Algebra.IsSeparable F E]
    [Fintype ι] (C : LinearCode E ι) :
    Fintype.card ι - Module.finrank F E * (Fintype.card ι - Module.finrank E C) ≤
      Module.finrank F (subfieldSubcode F C) := by
  have h := card_le_finrank_subfieldSubcode_add_mul F C
  omega

/-- **Subfield subcode minimum distance lower bound**: if $C|_F \ne \perp$, then the minimum Hamming
distance of $C|_F$ is at least the minimum Hamming distance of $C$. -/
theorem hammingMinDist_le_hammingMinDist_subfieldSubcode {F E ι : Type*}
    [Field F] [Field E] [Algebra F E] [Fintype ι] [DecidableEq F] [DecidableEq E]
    {C : LinearCode E ι} (h : subfieldSubcode F C ≠ ⊥) :
    (C : Set (ι → E)).hammingMinDist ≤ (subfieldSubcode F C : Set (ι → F)).hammingMinDist := by
  have hadd : (subfieldSubcode F C).toAddSubgroup ≠ ⊥ :=
    fun hbot ↦ h (Submodule.toAddSubgroup_injective hbot)
  obtain ⟨x, hx, hx0, hdist⟩ :=
    Set.exists_hammingNorm_eq_hammingMinDist (E := (subfieldSubcode F C).toAddSubgroup) hadd
  have hxC : wordEmbedMap F E ι x ∈ C := mem_subfieldSubcode.mp hx
  have hxE0 : wordEmbedMap F E ι x ≠ 0 :=
    fun h0 ↦ hx0 (wordEmbedMap_injective F E ι (by simpa using h0))
  calc (C : Set (ι → E)).hammingMinDist
      ≤ hammingNorm (wordEmbedMap F E ι x) :=
        Set.hammingMinDist_le_hammingNorm C.zero_mem hxC hxE0
    _ = hammingNorm x := hammingNorm_wordEmbedMap F E ι x
    _ = (subfieldSubcode F C : Set (ι → F)).hammingMinDist := hdist

/-- The **alternant code** $\mathcal{A}_k(\bm{x}, \bm{a}) =
(\mathrm{GRS}_k(\bm{x}, \bm{a})^\perp)|_F \le (\iota \to F)$ of degree $k$ over $F$ associated to a
support vector $\bm{x} : \iota \to E$ and a multiplier vector $\bm{a} : \iota \to E^\times$. -/
def alternantCode (F : Type*) {E ι : Type*} [Field F] [Field E] [Algebra F E] [Fintype ι]
    (x : ι → E) (a : ι → Eˣ) (k : ℕ) : LinearCode F ι :=
  subfieldSubcode F (TauCeti.grsCode x a k).euclideanDual

/-- Defining equation for `alternantCode`. -/
theorem alternantCode_def (F : Type*) {E ι : Type*} [Field F] [Field E] [Algebra F E] [Fintype ι]
    (x : ι → E) (a : ι → Eˣ) (k : ℕ) :
    alternantCode F x a k = subfieldSubcode F (TauCeti.grsCode x a k).euclideanDual :=
  (rfl)

/-- By Delsarte's theorem, the alternant code $\mathcal{A}_k(\bm{x}, \bm{a})$ equals the Euclidean
dual of the trace code of $\mathrm{GRS}_k(\bm{x}, \bm{a})$:
$\mathcal{A}_k(\bm{x}, \bm{a}) = \mathrm{Tr}(\mathrm{GRS}_k(\bm{x}, \bm{a}))^\perp$. -/
theorem alternantCode_eq_euclideanDual_traceCode_grsCode (F : Type*) {E ι : Type*}
    [Field F] [Field E] [Algebra F E] [FiniteDimensional F E] [Algebra.IsSeparable F E]
    [Fintype ι] (x : ι → E) (a : ι → Eˣ) (k : ℕ) :
    alternantCode F x a k = (traceCode F (TauCeti.grsCode x a k)).euclideanDual := by
  rw [alternantCode_def, euclideanDual_traceCode]

/-- Complementary dimension identity for an alternant code and the trace code of the corresponding
Generalized Reed–Solomon code:
$\dim_F(\mathcal{A}_k(\bm{x}, \bm{a})) + \dim_F(\mathrm{Tr}(\mathrm{GRS}_k(\bm{x}, \bm{a}))) =
|\iota|$. -/
theorem finrank_alternantCode_add_finrank_traceCode_grsCode (F : Type*) {E ι : Type*}
    [Field F] [Field E] [Algebra F E] [FiniteDimensional F E] [Algebra.IsSeparable F E]
    [Fintype ι] (x : ι → E) (a : ι → Eˣ) (k : ℕ) :
    Module.finrank F (alternantCode F x a k) +
      Module.finrank F (traceCode F (TauCeti.grsCode x a k)) = Fintype.card ι := by
  rw [alternantCode_eq_euclideanDual_traceCode_grsCode, add_comm,
    Submodule.finrank_add_finrank_euclideanDual]

/-- For every evaluation locus $\bm{x}$, multiplier vector $\bm{a}$, and degree bound $k$, the
dimension of $\mathrm{GRS}_k(\bm{x}, \bm{a})$ is at most $k$. -/
theorem finrank_grsCode_le {E ι : Type*} [Field E]
    (x : ι → E) (a : ι → Eˣ) (k : ℕ) :
    Module.finrank E (TauCeti.grsCode x a k) ≤ k := by
  have : Module.Finite E (Polynomial.degreeLT E k) :=
    Module.Finite.equiv (Polynomial.degreeLTEquiv E k).symm
  rw [TauCeti.grsCode_def]
  refine (LinearMap.finrank_range_le (TauCeti.grsEvalLinearMap x a k)).trans ?_
  rw [(Polynomial.degreeLTEquiv E k).finrank_eq, Module.finrank_fin_fun]

/-- **Alternant code dimension lower bound**:
$|\iota| - [E : F] k \le \dim_F(\mathcal{A}_k(\bm{x}, \bm{a}))$. -/
theorem card_sub_mul_le_finrank_alternantCode (F : Type*) {E ι : Type*}
    [Field F] [Field E] [Algebra F E] [FiniteDimensional F E] [Algebra.IsSeparable F E]
    [Fintype ι] (x : ι → E) (a : ι → Eˣ) (k : ℕ) :
    Fintype.card ι - Module.finrank F E * k ≤ Module.finrank F (alternantCode F x a k) := by
  have hsum := finrank_alternantCode_add_finrank_traceCode_grsCode F x a k
  have htr := (finrank_traceCode_le F (TauCeti.grsCode x a k)).trans
    (Nat.mul_le_mul_left (Module.finrank F E) (finrank_grsCode_le x a k))
  omega

/-- Subtraction-free characterization of minimal alternant code dimension: for an injective support
vector $\bm{x}$ and $k \le |\iota|$, $\dim_F(\mathcal{A}_k(\bm{x}, \bm{a})) + [E : F] k = |\iota|$
if and only if $\mathrm{GRS}_k(\bm{x}, \bm{a})$ has maximum trace dimension over $F$. -/
theorem finrank_alternantCode_add_mul_eq_card_iff (F : Type*) {E ι : Type*}
    [Field F] [Field E] [Algebra F E] [FiniteDimensional F E] [Algebra.IsSeparable F E]
    [Fintype ι] {x : ι → E} (hx : Function.Injective x) (a : ι → Eˣ)
    {k : ℕ} (hk : k ≤ Fintype.card ι) :
    Module.finrank F (alternantCode F x a k) + Module.finrank F E * k = Fintype.card ι ↔
      HasMaxTraceDim F (TauCeti.grsCode x a k) := by
  have hsum := finrank_alternantCode_add_finrank_traceCode_grsCode F x a k
  rw [hasMaxTraceDim_iff, TauCeti.finrank_grsCode hx a hk]
  omega

/-- Characterization of the minimal alternant code dimension $|\iota| - [E : F] k$: when $\bm{x}$ is
injective and $[E : F] k \le |\iota|$, $\dim_F(\mathcal{A}_k(\bm{x}, \bm{a})) =
|\iota| - [E : F] k$ if and only if $\mathrm{GRS}_k(\bm{x}, \bm{a})$ has maximum trace dimension
over $F$. -/
theorem finrank_alternantCode_eq_card_sub_mul_iff (F : Type*) {E ι : Type*}
    [Field F] [Field E] [Algebra F E] [FiniteDimensional F E] [Algebra.IsSeparable F E]
    [Fintype ι] {x : ι → E} (hx : Function.Injective x) (a : ι → Eˣ)
    {k : ℕ} (hmk : Module.finrank F E * k ≤ Fintype.card ι) :
    Module.finrank F (alternantCode F x a k) = Fintype.card ι - Module.finrank F E * k ↔
      HasMaxTraceDim F (TauCeti.grsCode x a k) := by
  have hm_pos : 0 < Module.finrank F E := Module.finrank_pos
  have hk : k ≤ Fintype.card ι :=
    (Nat.le_mul_of_pos_left k hm_pos).trans hmk
  rw [← finrank_alternantCode_add_mul_eq_card_iff F hx a hk]
  omega

end TraceDimensionAndDelsarte

/-! ### Support, generalized Hamming weights, Lemma 1, Lemma 2, and maximum trace probability -/

section MaxTraceDimProperties

/-- Coordinate support is invariant under multiplier vectors:
$\mathrm{supp}(C_{\bm{a}}) = \mathrm{supp}(C)$. -/
@[simp, grind =]
theorem subcodeSupport_multiplierCode {E ι : Type*} [Field E]
    (C : LinearCode E ι) (a : ι → Eˣ) :
    TauCeti.subcodeSupport (multiplierCode C a) = TauCeti.subcodeSupport C := by
  ext i
  simp only [TauCeti.mem_subcodeSupport, mem_multiplierCode]
  constructor
  · rintro ⟨_, ⟨x, hx, rfl⟩, hne⟩
    exact ⟨x, hx, right_ne_zero_of_mul hne⟩
  · rintro ⟨x, hx, hxi⟩
    exact ⟨fun j ↦ (a j : E) * x j, ⟨x, hx, rfl⟩, mul_ne_zero (Units.ne_zero (a i)) hxi⟩

/-- Every generalized Hamming weight is invariant under multiplier vectors:
$d_i(C_{\bm{a}}) = d_i(C)$. -/
@[simp, grind =]
theorem generalizedHammingWeight_multiplierCode {E ι : Type*} [Field E]
    (C : LinearCode E ι) (a : ι → Eˣ) (i : ℕ) :
    TauCeti.generalizedHammingWeight (multiplierCode C a) i =
      TauCeti.generalizedHammingWeight C i := by
  simp only [TauCeti.generalizedHammingWeight_def]
  congr 1
  ext w
  constructor
  · rintro ⟨D, hDC, hdim, hsupp⟩
    refine ⟨multiplierCode D a⁻¹, ?_, ?_, ?_⟩
    · simpa [multiplierCode_inv_cancel] using multiplierCode_mono a⁻¹ hDC
    · rw [finrank_multiplierCode, hdim]
    · rw [subcodeSupport_multiplierCode, hsupp]
  · rintro ⟨D, hDC, hdim, hsupp⟩
    refine ⟨multiplierCode D a, multiplierCode_mono a hDC, ?_, ?_⟩
    · rw [finrank_multiplierCode, hdim]
    · rw [subcodeSupport_multiplierCode, hsupp]

/-- The dimension of a linear code never exceeds the cardinality of its coordinate support:
$\dim_E(C) \le |\mathrm{supp}(C)|$. -/
theorem finrank_le_ncard_subcodeSupport {E ι : Type*} [Field E] [Finite ι]
    (C : LinearCode E ι) :
    Module.finrank E C ≤ (TauCeti.subcodeSupport C).ncard := by
  rw [← TauCeti.generalizedHammingWeight_finrank_eq_ncard_subcodeSupport]
  exact TauCeti.le_generalizedHammingWeight_self C le_rfl

/-- The coordinate support of the trace code is contained in the coordinate support of the parent
code: $\mathrm{supp}(\mathrm{Tr}(C)) \subseteq \mathrm{supp}(C)$. -/
theorem subcodeSupport_traceCode_subset (F : Type*) {E ι : Type*} [Field F] [Field E] [Algebra F E]
    (C : LinearCode E ι) :
    TauCeti.subcodeSupport (traceCode F C) ⊆ TauCeti.subcodeSupport C := by
  intro i hi
  rw [TauCeti.mem_subcodeSupport] at hi ⊢
  rcases hi with ⟨_, ⟨x, hx, rfl⟩, htr⟩
  refine ⟨x, hx, fun hxi ↦ htr ?_⟩
  simp [wordTraceMap_apply, hxi]

/-- The $F$-dimension of the trace code $\mathrm{Tr}(C)$ never exceeds the coordinate support size
$|\mathrm{supp}(C)|$. -/
theorem finrank_traceCode_le_ncard_subcodeSupport (F : Type*) {E ι : Type*}
    [Field F] [Field E] [Algebra F E] [Finite ι] (C : LinearCode E ι) :
    Module.finrank F (traceCode F C) ≤ (TauCeti.subcodeSupport C).ncard :=
  (finrank_le_ncard_subcodeSupport (traceCode F C)).trans
    (Set.ncard_le_ncard (subcodeSupport_traceCode_subset F C))

/-- The kernel $K = \ker(\mathrm{Tr}_{E/F} : (\iota \to E) \to (\iota \to F))$ of the coordinatewise
trace map, viewed as an $F$-submodule of $\iota \to E$. -/
def traceKernel (F E ι : Type*) [Field F] [Field E] [Algebra F E] :
    Submodule F (ι → E) :=
  LinearMap.ker (wordTraceMap F E ι)

/-- Defining equation for `traceKernel`. -/
theorem traceKernel_def (F E ι : Type*) [Field F] [Field E] [Algebra F E] :
    traceKernel F E ι = LinearMap.ker (wordTraceMap F E ι) :=
  (rfl)

/-- A word $x : \iota \to E$ lies in `traceKernel F E ι` if and only if its coordinatewise trace
vanishes. -/
@[simp, grind =]
theorem mem_traceKernel {F E ι : Type*} [Field F] [Field E] [Algebra F E] {x : ι → E} :
    x ∈ traceKernel F E ι ↔ wordTraceMap F E ι x = 0 :=
  Iff.rfl

/-- Characterization of trivial intersection with the trace kernel:
$C \cap K = \{0\}$ if and only if $\mathrm{Tr}(x) \ne 0$ for every nonzero $x \in C$. -/
theorem inf_traceKernel_eq_bot_iff (F : Type*) {E ι : Type*} [Field F] [Field E] [Algebra F E]
    (C : LinearCode E ι) :
    C.restrictScalars F ⊓ traceKernel F E ι = ⊥ ↔
      ∀ x ∈ C, x ≠ 0 → wordTraceMap F E ι x ≠ 0 := by
  rw [Submodule.eq_bot_iff]
  constructor
  · intro h x hx hx0 htr
    exact hx0 (h x ⟨hx, htr⟩)
  · rintro h x ⟨hx, htr⟩
    by_contra hx0
    exact h x hx hx0 htr

/-- Trivial-kernel characterization of maximum trace dimension: a linear code $C$ has maximum
trace dimension over $F$ if and only if $C \cap \ker(\mathrm{Tr}) = \{0\}$. -/
theorem hasMaxTraceDim_iff_inf_traceKernel_eq_bot (F : Type*) {E ι : Type*}
    [Field F] [Field E] [Algebra F E] [FiniteDimensional F E] [Finite ι]
    (C : LinearCode E ι) :
    HasMaxTraceDim F C ↔ C.restrictScalars F ⊓ traceKernel F E ι = ⊥ := by
  let f : C.restrictScalars F →ₗ[F] (ι → F) :=
    (wordTraceMap F E ι).comp (C.restrictScalars F).subtype
  have hrn : Module.finrank F (traceCode F C) + Module.finrank F (LinearMap.ker f) =
      Module.finrank F E * Module.finrank E C :=
    finrank_traceCode_add_finrank_ker F C
  have hdim : HasMaxTraceDim F C ↔ Module.finrank F (LinearMap.ker f) = 0 := by
    rw [hasMaxTraceDim_iff]; omega
  rw [hdim, Submodule.finrank_eq_zero, Submodule.eq_bot_iff, Submodule.eq_bot_iff]
  exact ⟨fun h x ⟨hx, htr⟩ ↦ congrArg Subtype.val (h ⟨x, hx⟩ htr),
    fun h ⟨x, hx⟩ htr ↦ Subtype.ext (h x ⟨hx, htr⟩)⟩

/-- Nonzero-trace characterization of maximum trace dimension: a linear code $C$ has maximum trace
dimension over $F$ if and only if every nonzero codeword $x \in C \setminus \{0\}$ has nonzero
trace $\mathrm{Tr}(x) \ne 0$. -/
theorem hasMaxTraceDim_iff_wordTraceMap_ne_zero (F : Type*) {E ι : Type*}
    [Field F] [Field E] [Algebra F E] [FiniteDimensional F E] [Finite ι]
    (C : LinearCode E ι) :
    HasMaxTraceDim F C ↔ ∀ x ∈ C, x ≠ 0 → wordTraceMap F E ι x ≠ 0 :=
  (hasMaxTraceDim_iff_inf_traceKernel_eq_bot F C).trans (inf_traceKernel_eq_bot_iff F C)

/-- Every $E$-linear subcode $D \le C$ of a code $C$ with maximum trace dimension also has maximum
trace dimension. -/
theorem HasMaxTraceDim.mono {F E ι : Type*} [Field F] [Field E] [Algebra F E]
    [FiniteDimensional F E] [Finite ι] {C D : LinearCode E ι}
    (hC : HasMaxTraceDim F C) (hDC : D ≤ C) :
    HasMaxTraceDim F D := by
  rw [hasMaxTraceDim_iff_wordTraceMap_ne_zero] at hC ⊢
  exact fun x hxD ↦ hC x (hDC hxD)

/-- Subcode-hereditary characterization of maximum trace dimension: a linear code $C$ has maximum
trace dimension over $F$ if and only if all of its $E$-linear subcodes $D \le C$ have maximum trace
dimension over $F$. -/
theorem hasMaxTraceDim_iff_forall_subcode (F : Type*) {E ι : Type*}
    [Field F] [Field E] [Algebra F E] [FiniteDimensional F E] [Finite ι]
    (C : LinearCode E ι) :
    HasMaxTraceDim F C ↔ ∀ D : LinearCode E ι, D ≤ C → HasMaxTraceDim F D :=
  ⟨fun hC _ hDC ↦ hC.mono hDC, fun h ↦ h C le_rfl⟩

/-- Four-way equivalence characterizing maximum trace dimension: for any finite field extension
$E / F$ and any $E$-linear code $C \le (\iota \to E)$ on a finite coordinate set $\iota$, the
following are equivalent:
1. $C$ has maximum trace dimension over $F$;
2. every $E$-linear subcode $D \le C$ has maximum trace dimension over $F$;
3. for every $x \in C$ with $x \ne 0$, $\mathrm{Tr}(x) \ne 0$;
4. $C \cap \ker(\mathrm{Tr}) = \{0\}$. -/
theorem hasMaxTraceDim_tfae (F : Type*) {E ι : Type*} [Field F] [Field E] [Algebra F E]
    [FiniteDimensional F E] [Finite ι] (C : LinearCode E ι) :
    List.TFAE
      [HasMaxTraceDim F C,
       ∀ D : LinearCode E ι, D ≤ C → HasMaxTraceDim F D,
       ∀ x ∈ C, x ≠ 0 → wordTraceMap F E ι x ≠ 0,
       C.restrictScalars F ⊓ traceKernel F E ι = ⊥] := by
  tfae_have 1 ↔ 2 := hasMaxTraceDim_iff_forall_subcode F C
  tfae_have 1 ↔ 3 := hasMaxTraceDim_iff_wordTraceMap_ne_zero F C
  tfae_have 1 ↔ 4 := hasMaxTraceDim_iff_inf_traceKernel_eq_bot F C
  tfae_finish

/-- Generalized Hamming weight necessary condition for maximum trace dimension: if $C_{\bm{a}}$ has
maximum trace dimension over $F$ for some multiplier vector $\bm{a} : \iota \to E^\times$, then the
generalized Hamming weights of $C$ satisfy $i [E : F] \le d_i(C)$ for all
$1 \le i \le \dim_E(C)$. -/
theorem mul_le_generalizedHammingWeight_of_hasMaxTraceDim {F E ι : Type*}
    [Field F] [Field E] [Algebra F E] [FiniteDimensional F E] [Finite ι]
    {C : LinearCode E ι} {a : ι → Eˣ} (ha : HasMaxTraceDim F (multiplierCode C a))
    {i : ℕ} (hi1 : 1 ≤ i) (hi : i ≤ Module.finrank E C) :
    i * Module.finrank F E ≤ TauCeti.generalizedHammingWeight C i := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hi1
  rw [TauCeti.le_generalizedHammingWeight_iff hi]
  intro D hDC hdim
  have hDa : HasMaxTraceDim F (multiplierCode D a) := ha.mono (multiplierCode_mono a hDC)
  calc (1 + j) * Module.finrank F E
      = Module.finrank F E * Module.finrank E (multiplierCode D a) := by
        rw [finrank_multiplierCode, hdim, mul_comm]
    _ = Module.finrank F (traceCode F (multiplierCode D a)) := hDa.symm
    _ ≤ (TauCeti.subcodeSupport (multiplierCode D a)).ncard :=
        finrank_traceCode_le_ncard_subcodeSupport F (multiplierCode D a)
    _ = (TauCeti.subcodeSupport D).ncard := by rw [subcodeSupport_multiplierCode]

/-- Converse conjecture for maximum trace dimension via generalized Hamming weights: for an
$E$-linear code $C \le (\iota \to E)$ over an extension field $E / F$, if $d_i(C) \ge i [E : F]$
holds for all $1 \le i \le \dim_E(C)$, then there exists a multiplier vector
$\bm{a} : \iota \to E^\times$ such that $C_{\bm{a}}$ has maximum trace dimension over $F$. -/
def MaxTraceDimConverseConjecture (F E ι : Type*) [Field F] [Field E] [Algebra F E]
    (C : LinearCode E ι) : Prop :=
  (∀ i : ℕ, 1 ≤ i → i ≤ Module.finrank E C →
    i * Module.finrank F E ≤ TauCeti.generalizedHammingWeight C i) →
  ∃ a : ι → Eˣ, HasMaxTraceDim F (multiplierCode C a)

/-- Defining equation for `MaxTraceDimConverseConjecture`. -/
theorem maxTraceDimConverseConjecture_def (F E ι : Type*) [Field F] [Field E] [Algebra F E]
    (C : LinearCode E ι) :
    MaxTraceDimConverseConjecture F E ι C =
      ((∀ i : ℕ, 1 ≤ i → i ≤ Module.finrank E C →
        i * Module.finrank F E ≤ TauCeti.generalizedHammingWeight C i) →
      ∃ a : ι → Eˣ, HasMaxTraceDim F (multiplierCode C a)) :=
  (rfl)

/-- Unfolding equivalence for `MaxTraceDimConverseConjecture`. -/
@[simp, grind =]
theorem maxTraceDimConverseConjecture_iff {F E ι : Type*} [Field F] [Field E] [Algebra F E]
    {C : LinearCode E ι} :
    MaxTraceDimConverseConjecture F E ι C ↔
      ((∀ i : ℕ, 1 ≤ i → i ≤ Module.finrank E C →
        i * Module.finrank F E ≤ TauCeti.generalizedHammingWeight C i) →
      ∃ a : ι → Eˣ, HasMaxTraceDim F (multiplierCode C a)) :=
  Iff.rfl

end MaxTraceDimProperties

/-! ### Proportion $P_C$ of multiplier vectors with maximum trace dimension -/

section MaxTraceDimProb

/-- `Fintype` instance on `ι → Eˣ` for a finite field `E` and finite coordinate set `ι`. -/
instance instFintypeMultiplierVec (E ι : Type*) [Field E] [Fintype E]
    [Fintype ι] : Fintype (ι → Eˣ) :=
  Fintype.ofFinite (ι → Eˣ)

/-- The finite set of multiplier vectors $\bm{a} \in (E^\times)^\iota$ for which the multiplier
code $C_{\bm{a}}$ has maximum trace dimension over $F$. -/
def maxTraceDimMultipliers (F : Type*) {E ι : Type*} [Field F] [Field E] [Fintype E]
    [Algebra F E] [Fintype ι] (C : LinearCode E ι) : Finset (ι → Eˣ) :=
  Finset.univ.filter fun a : ι → Eˣ ↦ HasMaxTraceDim F (multiplierCode C a)

/-- Defining equation for `maxTraceDimMultipliers`. -/
theorem maxTraceDimMultipliers_def (F : Type*) {E ι : Type*} [Field F] [Field E] [Fintype E]
    [Algebra F E] [Fintype ι] (C : LinearCode E ι) :
    maxTraceDimMultipliers F C =
      Finset.univ.filter fun a : ι → Eˣ ↦ HasMaxTraceDim F (multiplierCode C a) :=
  (rfl)

/-- A multiplier vector $\bm{a} : \iota \to E^\times$ belongs to `maxTraceDimMultipliers F C` if and
only if $C_{\bm{a}}$ has maximum trace dimension over $F$. -/
@[simp, grind =]
theorem mem_maxTraceDimMultipliers {F E ι : Type*} [Field F] [Field E] [Fintype E]
    [Algebra F E] [Fintype ι] {C : LinearCode E ι} {a : ι → Eˣ} :
    a ∈ maxTraceDimMultipliers F C ↔ HasMaxTraceDim F (multiplierCode C a) := by
  simp [maxTraceDimMultipliers_def]

/-- The **proportion $P_C$ of multiplier vectors with maximum trace dimension**: the ratio of the
number of multiplier vectors $\bm{a} \in (E^\times)^\iota$ such that $C_{\bm{a}}$ has maximum trace
dimension over $F$ to $|(E^\times)^\iota|$. -/
def maxTraceDimProb (F : Type*) {E ι : Type*} [Field F] [Field E] [Fintype E]
    [Algebra F E] [Fintype ι] (C : LinearCode E ι) : ℝ :=
  ((maxTraceDimMultipliers F C).card : ℝ) / (Fintype.card (ι → Eˣ) : ℝ)

/-- Defining equation for `maxTraceDimProb`. -/
theorem maxTraceDimProb_def (F : Type*) {E ι : Type*} [Field F] [Field E] [Fintype E]
    [Algebra F E] [Fintype ι] (C : LinearCode E ι) :
    maxTraceDimProb F C =
      ((maxTraceDimMultipliers F C).card : ℝ) / (Fintype.card (ι → Eˣ) : ℝ) :=
  (rfl)

/-- The proportion $P_C$ is nonnegative: $0 \le P_C$. -/
theorem maxTraceDimProb_nonneg (F : Type*) {E ι : Type*} [Field F] [Field E] [Fintype E]
    [Algebra F E] [Fintype ι] (C : LinearCode E ι) :
    0 ≤ maxTraceDimProb F C := by
  rw [maxTraceDimProb_def]
  exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

/-- The proportion $P_C$ never exceeds $1$: $P_C \le 1$. -/
theorem maxTraceDimProb_le_one (F : Type*) {E ι : Type*} [Field F] [Field E] [Fintype E]
    [Algebra F E] [Fintype ι] (C : LinearCode E ι) :
    maxTraceDimProb F C ≤ 1 := by
  rw [maxTraceDimProb_def]
  have hle : ((maxTraceDimMultipliers F C).card : ℝ) ≤ (Fintype.card (ι → Eˣ) : ℝ) := by
    exact_mod_cast (maxTraceDimMultipliers F C).card_le_univ
  have hpos : (0 : ℝ) < (Fintype.card (ι → Eˣ) : ℝ) := by
    exact_mod_cast Fintype.card_pos
  exact (div_le_one hpos).mpr hle

/-- The proportion $P_C$ is strictly positive if and only if there exists a multiplier vector
$\bm{a} : \iota \to E^\times$ such that $C_{\bm{a}}$ has maximum trace dimension over $F$. -/
theorem maxTraceDimProb_pos_iff (F : Type*) {E ι : Type*} [Field F] [Field E] [Fintype E]
    [Algebra F E] [Fintype ι] (C : LinearCode E ι) :
    0 < maxTraceDimProb F C ↔ ∃ a : ι → Eˣ, HasMaxTraceDim F (multiplierCode C a) := by
  rw [maxTraceDimProb_def]
  have hpos : (0 : ℝ) < (Fintype.card (ι → Eˣ) : ℝ) := by
    exact_mod_cast Fintype.card_pos
  rw [div_pos_iff_of_pos_right hpos, Nat.cast_pos, Finset.card_pos, Finset.Nonempty]
  simp only [mem_maxTraceDimMultipliers]

/-- The proportion $P_C$ equals zero if and only if no multiplier vector
$\bm{a} : \iota \to E^\times$ gives $C_{\bm{a}}$ maximum trace dimension over $F$. -/
theorem maxTraceDimProb_eq_zero_iff (F : Type*) {E ι : Type*} [Field F] [Field E] [Fintype E]
    [Algebra F E] [Fintype ι] (C : LinearCode E ι) :
    maxTraceDimProb F C = 0 ↔ ∀ a : ι → Eˣ, ¬ HasMaxTraceDim F (multiplierCode C a) := by
  have hnonneg := maxTraceDimProb_nonneg F C
  have hiff : maxTraceDimProb F C = 0 ↔ ¬ (0 < maxTraceDimProb F C) :=
    ⟨fun h hlt ↦ hlt.ne' h, fun h ↦ le_antisymm (not_lt.mp h) hnonneg⟩
  rw [hiff, maxTraceDimProb_pos_iff, not_exists]

/-- When the code length $|\iota|$ is strictly less than $[E : F] \dim_E(C)$, no multiplier code
$C_{\bm{a}}$ can have maximum trace dimension and therefore $P_C = 0$. -/
theorem maxTraceDimProb_eq_zero_of_card_lt (F : Type*) {E ι : Type*}
    [Field F] [Field E] [Fintype E] [Algebra F E] [Fintype ι] {C : LinearCode E ι}
    (hlt : Fintype.card ι < Module.finrank F E * Module.finrank E C) :
    maxTraceDimProb F C = 0 := by
  rw [maxTraceDimProb_eq_zero_iff]
  intro a ha
  have hle := mul_finrank_le_card_of_hasMaxTraceDim ha
  rw [finrank_multiplierCode] at hle
  omega

end MaxTraceDimProb

end Papers.arxiv_2309_00687

end
