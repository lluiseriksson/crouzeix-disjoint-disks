/-
  DisjointDisksCrouzeix.lean
  Pure Init-only Lean 4.36.0 formalization of exact algebraic, spectral,
  and phase-transition certificates for AIM Crouzeix Problem 1.8 (2016).

  Author: Lluis Eriksson
  License: MIT
  Standard axioms: subset of {propext, Quot.sound}
-/

namespace DisjointDisksCrouzeix

/-- Helper: x^2 >= 0 for all Int. -/
private theorem sq_nonneg_int (x : Int) : 0 ≤ x * x := by
  by_cases h : 0 ≤ x
  · exact Int.mul_nonneg h h
  · have hn : 0 ≤ -x := by omega
    have hnn : 0 ≤ (-x) * (-x) := Int.mul_nonneg hn hn
    rw [Int.neg_mul_neg] at hnn
    exact hnn

/-- Helper: expand (a - b)^2 = a^2 - 2ab + b^2 in Int. -/
private theorem sq_sub_int (a b : Int) :
    (a - b) * (a - b) = a * a - 2 * (a * b) + b * b := by
  rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
  have h : b * a = a * b := Int.mul_comm b a
  omega

/-- Helper: expand (a + b)^2 = a^2 + 2ab + b^2 in Int. -/
private theorem sq_add_int (a b : Int) :
    (a + b) * (a + b) = a * a + 2 * (a * b) + b * b := by
  rw [Int.add_mul, Int.mul_add, Int.mul_add]
  have h : b * a = a * b := Int.mul_comm b a
  omega

/-- Theorem 1a (Mobius Schwarz-Pick extremal identity, cleared denominators):
    For u = p/q and rho = 2*p*q / (q^2 + p^2), we have (rho - u)/(1 - u*rho) = u. -/
theorem mobius_schwarz_pick_extremal (p q : Int) :
    let r_num := 2 * p * q
    let r_den := q * q + p * p
    q * (r_num * q - p * r_den) = p * (r_den * q - p * r_num) := by
  dsimp only
  have h1 : q * (2 * p * q * q - p * (q * q + p * p))
      = q * (2 * p * q * q) - q * (p * (q * q)) - q * (p * (p * p)) := by
    rw [Int.mul_sub, Int.mul_add, Int.mul_add]; omega
  have h2 : p * ((q * q + p * p) * q - p * (2 * p * q))
      = p * (q * q * q) + p * (p * p * q) - p * (p * (2 * p * q)) := by
    rw [Int.mul_sub, Int.add_mul, Int.mul_add]
  have e1 : q * (2 * p * q * q) = 2 * (p * (q * q * q)) := by ac_rfl
  have e2 : q * (p * (q * q)) = p * (q * q * q) := by ac_rfl
  have e3 : q * (p * (p * p)) = p * (p * p * q) := by ac_rfl
  have e4 : p * (p * (2 * p * q)) = 2 * (p * (p * p * q)) := by ac_rfl
  omega

/-- Theorem 1b (Pythagorean and radical identity for c_1(Omega)):
    With u = p/q and rho = 2pq/(q^2+p^2), sqrt(1-rho^2) = (q^2-p^2)/(q^2+p^2)
    and 2*rho/(1 + sqrt(1-rho^2)) = 2*p/q. -/
theorem c1_algebraic_radical_identity (p q : Int) :
    (q * q - p * p) * (q * q - p * p) + (2 * p * q) * (2 * p * q)
      = (q * q + p * p) * (q * q + p * p) ∧
    (2 * (2 * p * q)) * q
      = (2 * p) * ((q * q + p * p) + (q * q - p * p)) := by
  constructor
  · rw [sq_sub_int, sq_add_int]
    have h : (2 * p * q) * (2 * p * q) = 4 * ((q * q) * (p * p)) := by
      have htmp : (2 * p * q) * (2 * p * q) = (2 * 2) * ((q * q) * (p * p)) := by ac_rfl
      rw [htmp]; rfl
    omega
  · have h1 : (q * q + p * p) + (q * q - p * p) = 2 * (q * q) := by omega
    rw [h1]
    ac_rfl

/-- Theorem 1c (Asymmetric two-disk aspect-ratio dominance):
    For disjoint disks with d > r1 + r2 and r2 >= r1, r2/(d - r1) >= r1/(d - r2). -/
theorem two_disk_aspect_ordering (d r1 r2 : Int)
    (h_disj : r1 + r2 < d) (h_ord : r1 ≤ r2) :
    r1 * (d - r1) ≤ r2 * (d - r2) := by
  have h_diff : r2 * (d - r2) - r1 * (d - r1) = (r2 - r1) * (d - r1 - r2) := by
    rw [Int.mul_sub, Int.mul_sub, Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_sub, Int.mul_sub]
    have c1 : r1 * r2 = r2 * r1 := Int.mul_comm r1 r2
    omega
  have h_nn : 0 ≤ (r2 - r1) * (d - r1 - r2) := Int.mul_nonneg (by omega) (by omega)
  omega

/-- Theorem 2a (Exact annihilation kernel cancellation on two disjoint disks):
    For c/d in (0, 1) and r = 2cd/(d^2+c^2), the Mobius pair f_1(v)=(c-dv)/(d-cv),
    f_2(u)=-(du+c)/(d+cu) satisfies f_1(r) = -c/d, f_2(-r) = c/d,
    hence f_ker(-a) + g_ker(-a) = 0 and f_ker(a) + g_ker(a) = 0. -/
theorem annihilation_kernel_cancellation (c d : Int) :
    let r_num := 2 * c * d
    let r_den := d * d + c * c
    d * (c * r_den - d * r_num) = (-c) * (d * r_den - c * r_num) ∧
    d * (-(c * r_den - d * r_num)) = c * (d * r_den - c * r_num) ∧
    (c + (c + (-c) - c) = 0 ∧ (-c) + ((-c) + c - (-c)) = 0) := by
  have hm := mobius_schwarz_pick_extremal c d
  dsimp only at hm ⊢
  refine ⟨?_, ?_, by omega, by omega⟩
  · have h1 : d * (c * (d * d + c * c) - d * (2 * c * d))
        = -(d * (2 * c * d * d - c * (d * d + c * c))) := by
      have hd : d * (2 * c * d) = 2 * c * d * d := by ac_rfl
      rw [hd, Int.mul_sub, Int.mul_sub]
      omega
    have h2 : (-c) * (d * (d * d + c * c) - c * (2 * c * d))
        = -(c * ((d * d + c * c) * d - c * (2 * c * d))) := by
      have hc : d * (d * d + c * c) = (d * d + c * c) * d := Int.mul_comm _ _
      rw [hc, Int.neg_mul]
    rw [h1, h2, hm]
  · have h1 : d * -(c * (d * d + c * c) - d * (2 * c * d))
        = d * (2 * c * d * d - c * (d * d + c * c)) := by
      have hd : d * (2 * c * d) = 2 * c * d * d := by ac_rfl
      rw [hd, Int.mul_neg, Int.mul_sub, Int.mul_sub]
      omega
    have h2 : c * (d * (d * d + c * c) - c * (2 * c * d))
        = c * ((d * d + c * c) * d - c * (2 * c * d)) := by
      have hc : d * (d * d + c * c) = (d * d + c * c) * d := Int.mul_comm _ _
      rw [hc]
    rw [h1, h2, hm]

/-- Theorem 2b (Strict sub-unity ratio 2t / (t + sqrt(1+t^2)) < 1 for all t >= 0):
    Cleared denominators: if s >= 0 and s^2 = t^2 + q^2 with q > 0 and t >= 0, then 2t < t + s. -/
theorem annihilation_ratio_sub_unity (t s q : Int)
    (hq : 0 < q) (ht : 0 ≤ t) (hs : 0 ≤ s) (hsq : s * s = t * t + q * q) :
    2 * t < t + s := by
  have hqq : 0 < q * q := Int.mul_pos hq hq
  have hlt : t * t < s * s := by omega
  have hts : t < s := by
    by_cases hlt' : t < s
    · exact hlt'
    · have hle : s ≤ t := by omega
      have hmul : s * s ≤ t * t := Int.mul_le_mul hle hle hs ht
      omega
  omega

/-- Theorem 2c (Positive-shift transfer dominance):
    For all delta = d/q >= 0 (q > 0, d >= 0), 2 + delta >= 1 + sqrt(1 + delta/2),
    equivalently 2*(q + d)^2 >= q*(2*q + d). -/
theorem positive_shift_transfer_dominance (d q : Int) (hq : 0 < q) (hd : 0 ≤ d) :
    q * (2 * q + d) ≤ 2 * ((q + d) * (q + d)) := by
  rw [sq_add_int]
  have h1 : q * (2 * q + d) = 2 * (q * q) + q * d := by rw [Int.mul_add]; ac_rfl
  have hqd : 0 ≤ q * d := Int.mul_nonneg (by omega) hd
  have hdd : 0 ≤ d * d := Int.mul_nonneg hd hd
  omega

/-- Theorem 3a (Exact Friedrichs-angle 2x2 pencil identity):
    With s^2 = 1 + t^2 and u^2 = (K1 - K2)^2 + (K1 + K2)^2 * t^2,
    setting M2 = (K1 + K2)*s + u (= 2*M), we have
    M2^4 - 4*(K1^2 + K2^2 + (K1+K2)^2*t^2)*M2^2 + 16*K1^2*K2^2 = 0. -/
theorem friedrichs_pencil_identity (K1 K2 t s u : Int)
    (hs : s * s = 1 + t * t)
    (hu : u * u = (K1 - K2) * (K1 - K2) + (K1 + K2) * (K1 + K2) * (t * t)) :
    let M2 := (K1 + K2) * s + u
    let B := K1 * K1 + K2 * K2 + (K1 + K2) * (K1 + K2) * (t * t)
    (M2 * M2) * (M2 * M2) - 4 * B * (M2 * M2) + 16 * (K1 * K1) * (K2 * K2) = 0 := by
  dsimp only
  let S := K1 + K2
  let D := K1 - K2
  let T := t * t
  let A := S * s
  let B := K1 * K1 + K2 * K2 + S * S * T
  have hA2 : A * A = S * S * (1 + T) := by
    have : A * A = (S * S) * (s * s) := by dsimp only [A]; ac_rfl
    rw [this, hs]
  have hS2D2 : S * S + D * D = 2 * (K1 * K1 + K2 * K2) := by
    dsimp only [S, D]; rw [sq_add_int, sq_sub_int]; omega
  have hS2mD2 : S * S - D * D = 4 * (K1 * K2) := by
    dsimp only [S, D]; rw [sq_add_int, sq_sub_int]; omega
  have hu' : u * u = D * D + S * S * T := hu
  have hsum : A * A + u * u = 2 * B := by
    dsimp only [B]
    rw [hA2, hu', Int.mul_add]
    have : S * S * 1 = S * S := Int.mul_one _
    omega
  have hdiff : A * A - u * u = 4 * (K1 * K2) := by
    rw [hA2, hu', Int.mul_add]
    have : S * S * 1 = S * S := Int.mul_one _
    omega
  have hM2sq : (A + u) * (A + u) = 2 * B + 2 * (A * u) := by
    rw [sq_add_int]; omega
  have hkey : ((A + u) * (A + u) - 2 * B) * ((A + u) * (A + u) - 2 * B)
      = (A * A + u * u) * (A * A + u * u) - (A * A - u * u) * (A * A - u * u) := by
    have hL : (A + u) * (A + u) - 2 * B = 2 * (A * u) := by omega
    rw [hL, sq_add_int, sq_sub_int]
    have h4 : (2 * (A * u)) * (2 * (A * u)) = 4 * ((A * A) * (u * u)) := by
      have htmp : (2 * (A * u)) * (2 * (A * u)) = (2 * 2) * ((A * A) * (u * u)) := by ac_rfl
      rw [htmp]; rfl
    omega
  rw [hsum, hdiff, sq_sub_int] at hkey
  have hB2 : (2 * B) * (2 * B) = 4 * (B * B) := by
    have htmp : (2 * B) * (2 * B) = (2 * 2) * (B * B) := by ac_rfl
    rw [htmp]; rfl
  have h4B : 2 * ((A + u) * (A + u) * (2 * B)) = 4 * B * ((A + u) * (A + u)) := by
    have htmp : 2 * ((A + u) * (A + u) * (2 * B)) = (2 * 2) * B * ((A + u) * (A + u)) := by ac_rfl
    rw [htmp]; rfl
  have h16 : (4 * (K1 * K2)) * (4 * (K1 * K2)) = 16 * (K1 * K1) * (K2 * K2) := by
    have htmp : (4 * (K1 * K2)) * (4 * (K1 * K2)) = (4 * 4) * (K1 * K1) * (K2 * K2) := by ac_rfl
    rw [htmp]; rfl
  change ((A + u) * (A + u)) * ((A + u) * (A + u)) - 4 * B * ((A + u) * (A + u)) + 16 * (K1 * K1) * (K2 * K2) = 0
  omega

/-- Theorem 3b (2x2 Jordan block exact disk spectral constant K(A_j, D_j) = r for r >= 1):
    Cleared denominators (r = R/Q >= 1, alpha = A/B):
    R^2*(B^2 - A^2)^2 + 4*Q^2*A^2*B^2 <= R^2*(B^2 + A^2)^2. -/
theorem jordan_disk_spectral_constant (R Q A B : Int)
    (hRQ : Q ≤ R) (hQ : 0 ≤ Q) :
    (R * R) * ((B * B - A * A) * (B * B - A * A)) + 4 * (Q * Q) * (A * A) * (B * B)
      ≤ (R * R) * ((B * B + A * A) * (B * B + A * A)) := by
  rw [sq_sub_int, sq_add_int]
  have hdiff : (R * R) * (B * B * (B * B) + 2 * (B * B * (A * A)) + A * A * (A * A))
             - (R * R) * (B * B * (B * B) - 2 * (B * B * (A * A)) + A * A * (A * A))
             = 4 * (R * R) * (A * A) * (B * B) := by
    rw [Int.mul_add, Int.mul_add, Int.mul_add, Int.mul_sub]
    have e1 : R * R * (2 * (B * B * (A * A))) = 2 * ((R * R) * (A * A) * (B * B)) := by ac_rfl
    have e2 : 4 * (R * R) * (A * A) * (B * B) = 4 * ((R * R) * (A * A) * (B * B)) := by ac_rfl
    omega
  have hQ2R2 : Q * Q ≤ R * R := Int.mul_le_mul hRQ hRQ hQ (by omega)
  have hAB : 0 ≤ (A * A) * (B * B) := Int.mul_nonneg (sq_nonneg_int A) (sq_nonneg_int B)
  have h4 : 4 * (Q * Q) * (A * A) * (B * B) ≤ 4 * (R * R) * (A * A) * (B * B) := by
    have hmul := Int.mul_le_mul_of_nonneg_right hQ2R2 hAB
    have e1 : 4 * (Q * Q) * (A * A) * (B * B) = 4 * ((Q * Q) * ((A * A) * (B * B))) := by ac_rfl
    have e2 : 4 * (R * R) * (A * A) * (B * B) = 4 * ((R * R) * ((A * A) * (B * B))) := by ac_rfl
    omega
  omega

/-- Theorem 4a (Exact secular factorization P(L, a) = (1 - a) * Q(L, a) for Case 1). -/
theorem secular_factorization_P_eq_1_minus_a_Q (L a : Int) :
    4 * ((L - a * a) * (L - a * a))
      - 16 * L * ((1 - a * a) * (1 - a * a))
      - (L - 1) * (L - a * a) * ((a + 1) * (a + 1))
    = (1 - a) * (L * L * (a + 3)
                 + L * (15 * a * a * a + 13 * a * a - 13 * a - 15)
                 - 3 * a * a * a - a * a) := by
  let a2 := a * a
  let a3 := a * a * a
  let a4 := a * a * a * a
  let L2 := L * L
  have ha2a : a2 * a = a3 := rfl
  have ha3a : a3 * a = a4 := rfl
  have ha22 : a2 * a2 = a4 := by dsimp only [a2, a4]; ac_rfl
  have hT1 : 4 * ((L - a2) * (L - a2)) = 4 * L2 - 8 * (L * a2) + 4 * a4 := by
    rw [sq_sub_int, ha22, Int.mul_add, Int.mul_sub]
    have : 4 * (2 * (L * a2)) = 8 * (L * a2) := by omega
    omega
  have hT2 : 16 * L * ((1 - a2) * (1 - a2)) = 16 * L - 32 * (L * a2) + 16 * (L * a4) := by
    rw [sq_sub_int, ha22, Int.mul_add, Int.mul_sub]
    have e1 : 16 * L * (1 * 1) = 16 * L := by
      have : (1 : Int) * 1 = 1 := rfl
      rw [this, Int.mul_one]
    have e2 : 16 * L * (2 * (1 * a2)) = 32 * (L * a2) := by
      have : 1 * a2 = a2 := Int.one_mul a2
      rw [this]; have htmp : 16 * L * (2 * a2) = (16 * 2) * (L * a2) := by ac_rfl
      rw [htmp]; rfl
    have e3 : 16 * L * a4 = 16 * (L * a4) := by ac_rfl
    omega
  have hT3 : (L - 1) * (L - a2) * ((a + 1) * (a + 1))
      = L2 * a2 + 2 * (L2 * a) + L2 - L * a4 - 2 * (L * a3) - 2 * (L * a2) - 2 * (L * a) - L
        + a4 + 2 * a3 + a2 := by
    have hL : (L - 1) * (L - a2) = L2 - L * a2 - L + a2 := by
      rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]; have : 1 * L = L := Int.one_mul L
      have : 1 * a2 = a2 := Int.one_mul a2; omega
    have hA : (a + 1) * (a + 1) = a2 + 2 * a + 1 := by
      rw [sq_add_int]; have : a * 1 = a := Int.mul_one a; omega
    rw [hL, hA]
    repeat (first | rw [Int.add_mul] | rw [Int.sub_mul] | rw [Int.mul_add] | rw [Int.mul_sub])
    have e1 : L2 * (2 * a) = 2 * (L2 * a) := by ac_rfl
    have e2 : L2 * 1 = L2 := Int.mul_one L2
    have e3 : L * a2 * a2 = L * a4 := by rw [Int.mul_assoc, ha22]
    have e4 : L * a2 * (2 * a) = 2 * (L * a3) := by
      have : L * a2 * (2 * a) = 2 * (L * (a2 * a)) := by ac_rfl
      rw [this, ha2a]
    have e5 : L * a2 * 1 = L * a2 := Int.mul_one _
    have e6 : L * (2 * a) = 2 * (L * a) := by ac_rfl
    have e7 : L * 1 = L := Int.mul_one L
    have e8 : a2 * (2 * a) = 2 * a3 := by
      have : a2 * (2 * a) = 2 * (a2 * a) := by ac_rfl
      rw [this, ha2a]
    have e9 : a2 * 1 = a2 := Int.mul_one a2
    omega
  have hRHS : (1 - a) * (L2 * (a + 3) + L * (15 * a3 + 13 * a2 - 13 * a - 15) - 3 * a3 - a2)
      = 3 * L2 - 2 * (L2 * a) - L2 * a2 + 15 * (L * a3) - 15 * (L * a4) + 13 * (L * a2)
        - 13 * (L * a3) - 13 * (L * a) + 13 * (L * a2) - 15 * L + 15 * (L * a)
        - 3 * a3 + 3 * a4 - a2 + a3 := by
    rw [Int.sub_mul, Int.one_mul]
    repeat (first | rw [Int.add_mul] | rw [Int.sub_mul] | rw [Int.mul_add] | rw [Int.mul_sub])
    have e1 : a * (L2 * a) = L2 * a2 := by dsimp only [a2]; ac_rfl
    have e2 : a * (L2 * 3) = 3 * (L2 * a) := by ac_rfl
    have e3 : L2 * 3 = 3 * L2 := Int.mul_comm L2 3
    have e4 : a * (L * (15 * a3)) = 15 * (L * a4) := by
      have : a * (L * (15 * a3)) = 15 * (L * (a3 * a)) := by ac_rfl
      rw [this, ha3a]
    have e5 : a * (L * (13 * a2)) = 13 * (L * a3) := by
      have : a * (L * (13 * a2)) = 13 * (L * (a2 * a)) := by ac_rfl
      rw [this, ha2a]
    have e6 : a * (L * (13 * a)) = 13 * (L * a2) := by dsimp only [a2]; ac_rfl
    have e7 : a * (L * 15) = 15 * (L * a) := by ac_rfl
    have e8 : L * (15 * a3) = 15 * (L * a3) := by ac_rfl
    have e9 : L * (13 * a2) = 13 * (L * a2) := by ac_rfl
    have e10 : L * (13 * a) = 13 * (L * a) := by ac_rfl
    have e11 : L * 15 = 15 * L := Int.mul_comm L 15
    have e12 : a * (3 * a3) = 3 * a4 := by
      have : a * (3 * a3) = 3 * (a3 * a) := by ac_rfl
      rw [this, ha3a]
    have e13 : a * a2 = a3 := by rw [Int.mul_comm, ha2a]
    omega
  have hc15 : 15 * a * a * a = 15 * a3 := by dsimp only [a3]; ac_rfl
  have hc13 : 13 * a * a = 13 * a2 := by dsimp only [a2]; ac_rfl
  have hc3 : 3 * a * a * a = 3 * a3 := by dsimp only [a3]; ac_rfl
  change 4 * ((L - a2) * (L - a2)) - 16 * L * ((1 - a2) * (1 - a2)) - (L - 1) * (L - a2) * ((a + 1) * (a + 1))
       = (1 - a) * (L2 * (a + 3) + L * (15 * a * a * a + 13 * a * a - 13 * a - 15) - 3 * a * a * a - a2)
  rw [hc15, hc13, hc3, hT1, hT2, hT3, hRHS]
  omega

/-- Theorem 4b (Strict convexity of Q in alpha and strict monotonicity in L). -/
theorem Q_strict_convexity_and_L_monotonicity (L q a b : Int)
    (hq : 0 < q) (hb : 0 < b) (hL1 : q ≤ L) (ha0 : 0 ≤ a) (ha1 : a ≤ b) :
    0 < 2 * ((45 * L - 9 * q) * a + (13 * L - q) * b) ∧
    (5 * q ≤ L →
      12 * (b * b * b) * q ≤
        2 * L * (a + 3 * b) * (b * b) + q * (15 * a * a * a + 13 * a * a * b - 13 * a * b * b - 15 * b * b * b)) := by
  constructor
  · have h1 : 0 ≤ (45 * L - 9 * q) * a := Int.mul_nonneg (by omega) ha0
    have h2 : 0 < (13 * L - q) * b := Int.mul_pos (by omega) hb
    omega
  · intro hL5
    have hb2 : 0 < b * b := Int.mul_pos hb hb
    have hb3 : 0 < b * b * b := Int.mul_pos hb2 hb
    have h_a3 : 0 ≤ a * a * a := Int.mul_nonneg (Int.mul_nonneg ha0 ha0) ha0
    have h_a2b : 0 ≤ a * a * b := Int.mul_nonneg (Int.mul_nonneg ha0 ha0) (by omega)
    have h_L : 10 * q * (a + 3 * b) * (b * b) ≤ 2 * L * (a + 3 * b) * (b * b) := by
      have hpos : 0 ≤ (a + 3 * b) * (b * b) := Int.mul_nonneg (by omega) (by omega)
      have := Int.mul_le_mul_of_nonneg_right (show 10 * q ≤ 2 * L by omega) hpos
      have e1 : 10 * q * (a + 3 * b) * (b * b) = (10 * q) * ((a + 3 * b) * (b * b)) := by ac_rfl
      have e2 : 2 * L * (a + 3 * b) * (b * b) = (2 * L) * ((a + 3 * b) * (b * b)) := by ac_rfl
      omega
    have h_inner : 12 * (b * b * b) ≤ 15 * (a * a * a) + 13 * (a * a * b) - 3 * (a * b * b) + 15 * (b * b * b) := by
      have h_ab2 : a * b * b ≤ b * b * b := by
        have := Int.mul_le_mul_of_nonneg_right ha1 (show 0 ≤ b * b by omega)
        have e1 : a * b * b = a * (b * b) := by ac_rfl
        have e2 : b * b * b = b * (b * b) := by ac_rfl
        omega
      omega
    have h_qmul := Int.mul_le_mul_of_nonneg_left h_inner (show 0 ≤ q by omega)
    have h_exp : 10 * q * (a + 3 * b) * (b * b)
               + q * (15 * a * a * a + 13 * a * a * b - 13 * a * b * b - 15 * b * b * b)
               = q * (15 * (a * a * a) + 13 * (a * a * b) - 3 * (a * b * b) + 15 * (b * b * b)) := by
      have h_lhs1 : 10 * q * (a + 3 * b) * (b * b)
          = q * (10 * (a * b * b) + 30 * (b * b * b)) := by
        rw [Int.mul_add, Int.add_mul, Int.mul_add]
        have e1 : 10 * q * a * (b * b) = q * (10 * (a * b * b)) := by ac_rfl
        have e2 : 10 * q * (3 * b) * (b * b) = q * (30 * (b * b * b)) := by
          have h1 : 10 * q * (3 * b) * (b * b) = (10 * 3) * (q * (b * b * b)) := by ac_rfl
          have h2 : q * (30 * (b * b * b)) = 30 * (q * (b * b * b)) := by ac_rfl
          rw [h1, h2]; rfl
        omega
      rw [h_lhs1, ← Int.mul_add]
      congr 1
      have : 15 * a * a * a = 15 * (a * a * a) := by ac_rfl
      have : 13 * a * a * b = 13 * (a * a * b) := by ac_rfl
      have : 13 * a * b * b = 13 * (a * b * b) := by ac_rfl
      have : 15 * b * b * b = 15 * (b * b * b) := by ac_rfl
      omega
    have e_end : 12 * (b * b * b) * q = q * (12 * (b * b * b)) := by ac_rfl
    omega

/-- Theorem 4c (Exact palindromic quartic to t_c^2 quadratic reduction):
    With 4*L*u = (L - 1)^2 (where u = t^2), we have identically
    15*L^4 + 10436*L^3 - 57766*L^2 + 10436*L + 15 = 16*L^2*(15*u^2 + 2624*u - 2304). -/
theorem palindromic_quartic_to_tc_quadratic (L u : Int)
    (hu : 4 * L * u = (L - 1) * (L - 1)) :
    15 * (L * L * L * L) + 10436 * (L * L * L) - 57766 * (L * L) + 10436 * L + 15
      = 16 * (L * L) * (15 * (u * u) + 2624 * u - 2304) := by
  have h1 : 16 * (L * L) * (u * u) = ((L - 1) * (L - 1)) * ((L - 1) * (L - 1)) := by
    have htmp : 16 * (L * L) * (u * u) = (4 * L * u) * (4 * L * u) := by
      have h4 : (4 * L * u) * (4 * L * u) = (4 * 4) * (L * L) * (u * u) := by ac_rfl
      rw [h4]; rfl
    rw [htmp, hu]
  have h2 : 16 * (L * L) * u = 4 * L * ((L - 1) * (L - 1)) := by
    have htmp : 16 * (L * L) * u = 4 * L * (4 * L * u) := by
      have h4 : 4 * L * (4 * L * u) = (4 * 4) * (L * L) * u := by ac_rfl
      rw [h4]; rfl
    rw [htmp, hu]
  have hL1 : (L - 1) * (L - 1) = L * L - 2 * L + 1 := by
    rw [sq_sub_int]; have : L * 1 = L := Int.mul_one L; omega
  have hL1sq : ((L - 1) * (L - 1)) * ((L - 1) * (L - 1))
      = L * L * L * L - 4 * (L * L * L) + 6 * (L * L) - 4 * L + 1 := by
    rw [hL1, sq_add_int, sq_sub_int]
    have e1 : L * L * (L * L) = L * L * L * L := by ac_rfl
    have e2 : L * L * (2 * L) = 2 * (L * L * L) := by ac_rfl
    have e3 : (2 * L) * (2 * L) = 4 * (L * L) := by
      have htmp : (2 * L) * (2 * L) = (2 * 2) * (L * L) := by ac_rfl
      rw [htmp]; rfl
    have e4 : (L * L - 2 * L) * 1 = L * L - 2 * L := Int.mul_one _
    omega
  have hL1m : 4 * L * ((L - 1) * (L - 1)) = 4 * (L * L * L) - 8 * (L * L) + 4 * L := by
    rw [hL1, Int.mul_add, Int.mul_sub]
    have e1 : 4 * L * (L * L) = 4 * (L * L * L) := by ac_rfl
    have e2 : 4 * L * (2 * L) = 8 * (L * L) := by
      have htmp : 4 * L * (2 * L) = (4 * 2) * (L * L) := by ac_rfl
      rw [htmp]; rfl
    have e3 : 4 * L * 1 = 4 * L := Int.mul_one _
    omega
  have hR : 16 * (L * L) * (15 * (u * u) + 2624 * u - 2304)
      = 15 * (16 * (L * L) * (u * u)) + 2624 * (16 * (L * L) * u) - 36864 * (L * L) := by
    rw [Int.mul_sub, Int.mul_add]
    have e1 : 16 * (L * L) * (15 * (u * u)) = 15 * (16 * (L * L) * (u * u)) := by ac_rfl
    have e2 : 16 * (L * L) * (2624 * u) = 2624 * (16 * (L * L) * u) := by ac_rfl
    have e3 : 16 * (L * L) * 2304 = 36864 * (L * L) := by
      have htmp : 16 * (L * L) * 2304 = (16 * 2304) * (L * L) := by ac_rfl
      rw [htmp]; rfl
    omega
  rw [hR, h1, h2, hL1sq, hL1m]
  omega

/-- Theorem 4d (Exact alpha_c palindromic quartic reduction and discriminants):
    With w * a = a^2 + 1, 15*a^4 - 4*a^3 - 294*a^2 - 4*a + 15 = a^2 * (15*w^2 - 4*w - 324),
    (-4)^2 - 4*15*(-324) = 1024 * 19, and 2624^2 + 4*15*2304 = 1024 * 19^3. -/
theorem alpha_c_and_tc_discriminants (a w : Int) (hw : w * a = a * a + 1) :
    15 * (a * a * a * a) - 4 * (a * a * a) - 294 * (a * a) - 4 * a + 15
      = (a * a) * (15 * (w * w) - 4 * w - 324) ∧
    (-4 : Int) * (-4) - 4 * 15 * (-324) = 1024 * 19 ∧
    (2624 : Int) * 2624 + 4 * 15 * 2304 = 1024 * 19 * 19 * 19 := by
  refine ⟨?_, by omega, by omega⟩
  have h1 : (a * a) * (w * w) = (a * a + 1) * (a * a + 1) := by
    have : (a * a) * (w * w) = (w * a) * (w * a) := by ac_rfl
    rw [this, hw]
  have h2 : (a * a) * w = a * (a * a + 1) := by
    have : (a * a) * w = a * (w * a) := by ac_rfl
    rw [this, hw]
  have hsq : (a * a + 1) * (a * a + 1) = a * a * a * a + 2 * (a * a) + 1 := by
    rw [sq_add_int]; have : a * a * (a * a) = a * a * a * a := by ac_rfl
    have : a * a * 1 = a * a := Int.mul_one _; omega
  have hm : a * (a * a + 1) = a * a * a + a := by
    rw [Int.mul_add, Int.mul_one, ← Int.mul_assoc]
  have hR : (a * a) * (15 * (w * w) - 4 * w - 324)
      = 15 * ((a * a) * (w * w)) - 4 * ((a * a) * w) - 324 * (a * a) := by
    rw [Int.mul_sub, Int.mul_sub]
    have e1 : a * a * (15 * (w * w)) = 15 * (a * a * (w * w)) := by ac_rfl
    have e2 : a * a * (4 * w) = 4 * (a * a * w) := by ac_rfl
    have e3 : a * a * 324 = 324 * (a * a) := Int.mul_comm _ _
    omega
  rw [hR, h1, h2, hsq, hm]
  omega

/-- Theorem 4e (Case 2 permanent non-constant Blaschke dominance for ALL t >= 0):
    For every t = p/q (q > 0), 4 + 5*t^2 > (t + sqrt(1+t^2))^2,
    cleared: (3*(q^2 + p^2))^2 - 4*p^2*(q^2 + p^2) = (q^2 + p^2)*(9*q^2 + 5*p^2) > 0. -/
theorem case2_permanent_blaschke_dominance (p q : Int) (hq : 0 < q) :
    let u := q * q + p * p
    (3 * u) * (3 * u) - 4 * (p * p) * u = u * (9 * (q * q) + 5 * (p * p)) ∧
    0 < u * (9 * (q * q) + 5 * (p * p)) := by
  dsimp only
  let u := q * q + p * p
  have h_id : (3 * u) * (3 * u) - 4 * (p * p) * u = u * (9 * (q * q) + 5 * (p * p)) := by
    have h1 : (3 * u) * (3 * u) = u * (9 * u) := by
      have htmp : (3 * u) * (3 * u) = u * ((3 * 3) * u) := by ac_rfl
      rw [htmp]; rfl
    have h2 : 4 * (p * p) * u = u * (4 * (p * p)) := by ac_rfl
    rw [h1, h2, ← Int.mul_sub]
    congr 1
    dsimp only [u]
    omega
  have hqq : 0 < q * q := Int.mul_pos hq hq
  have hpp : 0 ≤ p * p := sq_nonneg_int p
  have hu : 0 < u := by dsimp only [u]; omega
  have hfac : 0 < 9 * (q * q) + 5 * (p * p) := by omega
  exact ⟨h_id, Int.mul_pos hu hfac⟩

/-- Theorem 4f (Case 2 asymptotic Blaschke optimum alpha_inf = (2 - sqrt(2))/4 and slope sqrt(71 + 8*sqrt(2))/4):
    In Z[s] with s^2 = 2, setting A = 2 - s (= 4*alpha_inf), we have:
    (1) A^2 - 4*A + 2 = 0 (critical point of g_2);
    (2) 4*(16 - A^2)^2 + 16*(4 + A)^2 = 16*(71 + 8*s). -/
theorem case2_asymptotic_slope_identity (s : Int) (hs : s * s = 2) :
    let A := 2 - s
    A * A - 4 * A + 2 = 0 ∧
    4 * ((16 - A * A) * (16 - A * A)) + 16 * ((4 + A) * (4 + A)) = 16 * (71 + 8 * s) := by
  dsimp only
  have hA2 : (2 - s) * (2 - s) = 6 - 4 * s := by
    rw [sq_sub_int]; omega
  constructor
  · omega
  · have h16m : 16 - (2 - s) * (2 - s) = 10 + 4 * s := by omega
    have h4p : 4 + (2 - s) = 6 - s := by omega
    rw [h16m, h4p, sq_add_int, sq_sub_int]
    have e1 : (4 * s) * (4 * s) = 16 * (s * s) := by
      have htmp : (4 * s) * (4 * s) = (4 * 4) * (s * s) := by ac_rfl
      rw [htmp]; rfl
    omega

end DisjointDisksCrouzeix
