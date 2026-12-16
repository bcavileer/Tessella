module

public import Tessella.Exact.Lattices.E8.Edges
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# The real E8 lattice

The columns of {lit}`basis` are the executable doubled simple roots.  The integer
Gram certificates imply evenness, determinant one and self-duality of their
real half-scaled span.  The parity theorem connects that span to `E8.roots`.
-/

public section

namespace Tessella.Exact.E8
open Matrix

abbrev Index := Fin 8
abbrev IntMatrix := Matrix Index Index ℤ
abbrev IntVector := Index → ℤ

@[expose] def basis : IntMatrix :=
  fun i j => (simpleRoots[j.val]!).getD i.val 0

@[expose] def gram : IntMatrix :=
  !![2,0,-1,0,0,0,0,0; 0,2,0,-1,0,0,0,0;
     -1,0,2,-1,0,0,0,0; 0,-1,-1,2,-1,0,0,0; 0,0,0,-1,2,-1,0,0;
     0,0,0,0,-1,2,-1,0; 0,0,0,0,0,-1,2,-1; 0,0,0,0,0,0,-1,2]

private def gramInverse : IntMatrix :=
  !![4,5,7,10,8,6,4,2; 5,8,10,15,12,9,6,3;
     7,10,14,20,16,12,8,4; 10,15,20,30,24,18,12,6; 8,12,16,24,20,15,10,5;
     6,9,12,18,15,12,8,4; 4,6,8,12,10,8,6,3; 2,3,4,6,5,4,3,2]

private def gramHalf : IntMatrix :=
  .of fun i j => if i = j then 1 else if i < j then gram i j else 0

set_option maxHeartbeats 1000000

theorem basis_gram : basisᵀ * basis = (4 : ℤ) • gram := by decide +kernel

private theorem inverse_certificate : gram * gramInverse = 1 := by decide +kernel

private theorem reconstruct_certificate :
    basis * gramInverse * basisᵀ = (4 : ℤ) • (1 : IntMatrix) := by decide +kernel

private theorem halves_certificate : gramHalf + gramHalfᵀ = gram := by decide +kernel

theorem unimodular : gram.det = 1 := by
  have h := congrArg Matrix.det inverse_certificate
  rw [Matrix.det_mul, Matrix.det_one] at h
  rcases Int.mul_eq_one_iff_eq_one_or_neg_one.mp h with h | h
  · exact h.1
  · have hb := congrArg Matrix.det basis_gram
    rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_smul, h.1] at hb
    norm_num [Index] at hb
    nlinarith [sq_nonneg basis.det]

@[expose] def castMatrix (m : IntMatrix) : Matrix Index Index ℝ :=
  m.map (Int.castRingHom ℝ)

@[expose] def castVector (n : IntVector) : Index → ℝ := fun i => n i

noncomputable section

@[expose] def place (n : IntVector) : Index → ℝ :=
  (1 / 2 : ℝ) • (castMatrix basis *ᵥ castVector n)

@[expose] def lattice : Set (Index → ℝ) := Set.range place

@[expose] def dual (s : Set (Index → ℝ)) : Set (Index → ℝ) :=
  {x | ∀ y ∈ s, ∃ z : ℤ, x ⬝ᵥ y = (z : ℝ)}

private theorem cast_mv (m : IntMatrix) (n : IntVector) :
    castVector (m *ᵥ n) = castMatrix m *ᵥ castVector n := by
  ext i
  simp [castVector, castMatrix, Matrix.mulVec, dotProduct]

private theorem cast_prod (n m : IntVector) :
    ((n ⬝ᵥ m : ℤ) : ℝ) = castVector n ⬝ᵥ castVector m := by
  simp [dotProduct, castVector]

private theorem cast_mul (m n : IntMatrix) :
    castMatrix (m * n) = castMatrix m * castMatrix n := by
  ext i j
  simp [castMatrix, Matrix.mul_apply]

private theorem cast_four (m : IntMatrix) :
    castMatrix ((4 : ℤ) • m) = (4 : ℝ) • castMatrix m := by
  ext i j
  change (((4 * m i j : ℤ) : ℝ)) = 4 * (m i j : ℝ)
  push_cast
  rfl

private theorem cast_transpose (m : IntMatrix) :
    castMatrix mᵀ = (castMatrix m)ᵀ := by ext; rfl

private theorem cast_one : castMatrix 1 = 1 := by
  ext i j
  by_cases h : i = j <;> simp [castMatrix, Matrix.one_apply, h]

theorem place_dot (n m : IntVector) :
    place n ⬝ᵥ place m = ((n ⬝ᵥ gram *ᵥ m : ℤ) : ℝ) := by
  have h : (castMatrix basis)ᵀ * castMatrix basis = (4 : ℝ) • castMatrix gram := by
    have h' := congrArg castMatrix basis_gram
    simpa only [cast_mul, cast_four, cast_transpose] using h'
  rw [cast_prod, cast_mv, place, place, smul_dotProduct, dotProduct_smul,
    dotProduct_comm (castMatrix basis *ᵥ castVector n), dotProduct_mulVec,
    ← mulVec_transpose, mulVec_mulVec, h, smul_mulVec, smul_dotProduct,
    dotProduct_comm _ (castVector n)]
  simp only [smul_eq_mul]
  ring

theorem even_lattice (x : Index → ℝ) (hx : x ∈ lattice) :
    ∃ k : ℤ, x ⬝ᵥ x = 2 * (k : ℝ) := by
  obtain ⟨n, rfl⟩ := hx
  refine ⟨n ⬝ᵥ gramHalf *ᵥ n, ?_⟩
  rw [place_dot, ← halves_certificate, add_mulVec, dotProduct_add, mulVec_transpose,
    dotProduct_comm n (n ᵥ* gramHalf), ← dotProduct_mulVec]
  push_cast
  ring

theorem self_dual : dual lattice = lattice := by
  ext x
  constructor
  · intro hx
    have coord (i : Index) : ∃ z : ℤ, ((castMatrix basis)ᵀ *ᵥ x) i = 2 * (z : ℝ) := by
      obtain ⟨z, hz⟩ := hx _ ⟨Pi.single i 1, rfl⟩
      refine ⟨z, ?_⟩
      have hs : castVector (Pi.single i 1) = Pi.single i 1 := by
        ext j
        by_cases h : j = i <;> simp_all [castVector]
      rw [place, hs, dotProduct_smul, dotProduct_mulVec, dotProduct_single_one,
        ← mulVec_transpose, smul_eq_mul] at hz
      linarith
    choose z hz using coord
    have he : castVector z = (1 / 2 : ℝ) • ((castMatrix basis)ᵀ *ᵥ x) := by
      ext i
      simp [castVector, hz]
    have hmat : castMatrix basis * castMatrix gramInverse * (castMatrix basis)ᵀ =
        (4 : ℝ) • 1 := by
      have h' := congrArg castMatrix reconstruct_certificate
      simpa only [cast_mul, cast_four, cast_one, cast_transpose] using h'
    refine ⟨gramInverse *ᵥ z, ?_⟩
    rw [place, cast_mv, he, mulVec_smul, mulVec_smul, mulVec_mulVec,
      mulVec_mulVec, hmat, smul_mulVec, one_mulVec]
    norm_num [smul_smul]
  · rintro ⟨n, rfl⟩ _ ⟨m, rfl⟩
    exact ⟨_, place_dot n m⟩

private def coefficients (x : IntVector) : IntVector :=
  ![x 7, (x 0+x 1+x 2+x 3+x 4+x 5+x 6+5*x 7)/4,
    (-x 0+x 1+x 2+x 3+x 4+x 5+x 6+7*x 7)/4,
    (x 2+x 3+x 4+x 5+x 6+5*x 7)/2, (x 3+x 4+x 5+x 6+4*x 7)/2,
    (x 4+x 5+x 6+3*x 7)/2, (x 5+x 6+2*x 7)/2, (x 6+x 7)/2]

private theorem parity_iff (x : IntVector) : LatticeCoordinates (List.ofFn x) ↔
    (x 0+x 1+x 2+x 3+x 4+x 5+x 6+x 7) % 4 = 0 ∧
      ((∀ i, x i % 2 = 0) ∨ ∀ i, x i % 2 = 1) := by
  simp [LatticeCoordinates, Index, Fin.forall_fin_succ, add_assoc]

theorem span_iff (x : IntVector) :
    LatticeCoordinates (List.ofFn x) ↔ ∃ n : IntVector, basis *ᵥ n = x := by
  rw [parity_iff]
  constructor
  · intro ⟨h, hp⟩
    have same (i : Index) : x i % 2 = x 7 % 2 := by rcases hp with he | ho <;> simp [*]
    have h0 := same 0; have h1 := same 1; have h2 := same 2; have h3 := same 3
    have h4 := same 4; have h5 := same 5; have h6 := same 6
    refine ⟨coefficients x, ?_⟩
    ext i
    fin_cases i <;>
      norm_num [basis, simpleRoots, coefficients, mulVec, dotProduct, Fin.sum_univ_succ] <;> omega
  · rintro ⟨n, rfl⟩
    constructor
    · norm_num [basis, simpleRoots, mulVec, dotProduct, Fin.sum_univ_succ]; omega
    · by_cases h : n 0 % 2 = 0
      · left; intro i; fin_cases i <;>
          norm_num [basis, simpleRoots, mulVec, dotProduct, Fin.sum_univ_succ] <;> omega
      · right; intro i; fin_cases i <;>
          norm_num [basis, simpleRoots, mulVec, dotProduct, Fin.sum_univ_succ] <;> omega

theorem lattice_iff_double (x : IntVector) :
    ((1 / 2 : ℝ) • castVector x) ∈ lattice ↔ LatticeCoordinates (List.ofFn x) := by
  rw [span_iff]
  constructor
  · rintro ⟨n, hn⟩
    refine ⟨n, ?_⟩
    rw [place, ← cast_mv] at hn
    ext i
    have he := congrFun hn i
    change (1 / 2 : ℝ) * ((basis *ᵥ n) i : ℝ) = (1 / 2 : ℝ) * (x i : ℝ) at he
    exact_mod_cast (show (((basis *ᵥ n) i : ℝ)) = (x i : ℝ) by linarith)
  · rintro ⟨n, rfl⟩
    exact ⟨n, by rw [place, cast_mv]⟩

theorem root_shell_double (x : IntVector) :
    List.ofFn x ∈ roots ↔
      ((1 / 2 : ℝ) • castVector x) ∈ lattice ∧ coordinateNormSq (List.ofFn x) = 8 := by
  rw [root_iff, lattice_iff_double]

theorem double_norm (x : IntVector) :
    ((1 / 2 : ℝ) • castVector x) ⬝ᵥ ((1 / 2 : ℝ) • castVector x) =
      ((coordinateNormSq (List.ofFn x) : ℕ) : ℝ) / 4 := by
  have habs (z : ℤ) : (((z.natAbs ^ 2 : ℕ) : ℝ)) = (z : ℝ) ^ 2 := by
    rw [Nat.cast_pow, ← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs, sq_abs]
  simp [coordinateNormSq, Tessella.Exact.E8.sq, dotProduct, castVector, habs, Fin.sum_univ_succ]
  ring

theorem real_root_shell (y : Index → ℝ) :
    y ∈ lattice ∧ y ⬝ᵥ y = 2 ↔
      ∃ x : IntVector, y = (1 / 2 : ℝ) • castVector x ∧ List.ofFn x ∈ roots := by
  constructor
  · rintro ⟨⟨n, rfl⟩, hn⟩
    let x := basis *ᵥ n
    have he : place n = (1 / 2 : ℝ) • castVector x := by rw [place, cast_mv]
    refine ⟨x, he, (root_shell_double x).mpr ⟨⟨n, he⟩, ?_⟩⟩
    have hnorm := double_norm x
    rw [← he, hn] at hnorm
    have : ((coordinateNormSq (List.ofFn x) : ℕ) : ℝ) = 8 := by linarith
    exact_mod_cast this
  · rintro ⟨x, rfl, hx⟩
    obtain ⟨hl, hn⟩ := (root_shell_double x).mp hx
    refine ⟨hl, ?_⟩
    rw [double_norm, hn]
    norm_num

end
end Tessella.Exact.E8
