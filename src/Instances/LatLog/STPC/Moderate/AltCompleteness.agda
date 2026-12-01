-- Work-in-progress
{-# OPTIONS --safe #-}

module Instances.LatLog.STPC.Moderate.AltCompleteness where

open import Instances.LatLog.STPC.Calculus

open import Instances.LatLog.Semantics.Entailment
import Instances.LatLog.Semantics.Interpretation as Interpretation
import Instances.LatLog.Semantics.Soundness as Soundness

open import Function using (_∘_)
open import Data.Sum using (inj₁ ; inj₂)
open import Data.Product
  using (Σ ; ∃ ; ∃₂ ; _,_ ; -,_ ; proj₁ ; proj₂ ; uncurry) renaming (_×_  to  _×′_) 
open import Relation.Binary.PropositionalEquality using (_≡_)
  renaming (refl to ≡-refl ; sym to ≡-sym ; trans to ≡-trans
  ; cong to ≡-cong ; cong₂ to ≡-cong₂ ; subst to ≡-subst)

open import Instances.LatLog.STPC.Moderate.Conversion

open import Family.Base Ctx
open import Family.CartesianClosure Ctx
open import Family.Cocartesian Ctx

-----------------------
-- Base cover system --
-----------------------

data K (X : Ctx → Set) : Ctx → Set where
  return : X Γ → K X Γ
  dead   : Γ ⊢ 𝟘 → K X Γ
  branch : Γ ⊢ (a ＋ b) → K X ([] `, a) → K X ([] `, b) → K X Γ

data _K-≋_ {𝒫 : Psh} : {Γ : Ctx} (x y : K (𝒫 ₀_) Γ) → Set where
  return : {x y : 𝒫 ₀ Γ}
    → x ≋[ 𝒫 ] y
    → return x K-≋ return y
  dead   : {t : Γ ⊢ 𝟘}
    → dead t K-≋ dead t 
  branch : {t : Γ ⊢ (a ＋ b)} {k₁ k₁' : K (𝒫 ₀_) ([] `, a)} {k₂ k₂' : K (𝒫 ₀_) ([] `, b)}
    → _K-≋_ {𝒫} k₁ k₁' → _K-≋_ {𝒫} k₂ k₂'
    → branch t k₁ k₂ K-≋ branch t k₁' k₂'

K-≋[]-syn : (𝒫 : Psh) → (x y : K (𝒫 ₀_) Γ) → Set
K-≋[]-syn {Γ = Γ} 𝒫 = _K-≋_ {𝒫} {Γ}

syntax K-≋[]-syn 𝒫 x y = x K-≋[ 𝒫 ] y

module _ {𝒫 : Psh} where
  K-≋-refl : (k : K (𝒫 ₀_) Γ) → k K-≋[ 𝒫 ] k
  K-≋-refl (return x)       = return ≋[ 𝒫 ]-refl
  K-≋-refl (dead x)         = dead
  K-≋-refl (branch x k₁ k₂) = branch (K-≋-refl k₁) (K-≋-refl k₂)

  K-≋-sym : {k k' : K (𝒫 ₀_) Γ} → k K-≋[ 𝒫 ] k' → k' K-≋[ 𝒫 ] k
  K-≋-sym (return p)   = return (≋[ 𝒫 ]-sym p)
  K-≋-sym dead         = dead
  K-≋-sym (branch p q) = branch (K-≋-sym p) (K-≋-sym q)


  K-≋-trans : {k₁ k₂ k₃ : K (𝒫 ₀_) Γ} → k₁ K-≋[ 𝒫 ] k₂ → k₂ K-≋[ 𝒫 ] k₃ → k₁ K-≋[ 𝒫 ] k₃
  K-≋-trans (return p)    (return q)    = return (≋[ 𝒫 ]-trans p q)
  K-≋-trans dead          dead          = dead
  K-≋-trans (branch p q) (branch p' q') = branch (K-≋-trans p p') (K-≋-trans q q')

open import Family.Monad Ctx

𝒦₀ : Psh → Psh
𝒦₀ 𝒫 = record
  { Fam     = K (𝒫 ₀_)
  ; _≋_     = λ x y → x K-≋[ 𝒫 ] y
  ; ≋-equiv = λ _ → record
    { refl  = K-≋-refl _
    ; sym   = K-≋-sym
    ; trans = K-≋-trans
    }
  }

open _→̇_

iden : {𝒫 : Psh} → 𝒫 →̇ 𝒦₀ 𝒫
iden .fun   p     = return p
iden .pres-≋ p≋p' = return p≋p'

trans : {𝒫 𝒬 : Psh} → 𝒫 →̇ 𝒦₀ 𝒬 → 𝒦₀ 𝒫 →̇ 𝒦₀ 𝒬
-- underlying function
trans f .fun (return x)      = f .apply x
trans f .fun (dead x)        = dead x
trans f .fun (branch x k k') = branch x (trans f .apply k) (trans f .apply k')
-- preserves equality
trans f .pres-≋ (return x≋y)           = f .apply-≋ x≋y
trans f .pres-≋ dead                   = dead
trans f .pres-≋ (branch k₁≋k₁' k₂≋k₂') = branch (trans f .pres-≋ k₁≋k₁') (trans f .pres-≋ k₂≋k₂')

trans-pres-≈ : {𝒫 𝒬 : Psh} {f f' : 𝒫 →̇ 𝒦₀ 𝒬} → f ≈̇ f' → trans f ≈̇ trans f'
trans-pres-≈ {𝒫} {𝒬} {f = f} {f'} f≈f' = proof-≈̇ aux
  where
  aux : (k : 𝒦₀ 𝒫 ₀ Γ) → trans f .apply k K-≋[ 𝒬 ] trans f' .apply k
  aux (return x)      = apply-≈̇ f≈f' x
  aux (dead x)        = dead
  aux (branch x k k') = branch (aux k) (aux k')

trans-assoc : {𝒫 𝒬 ℛ : Psh} (f : 𝒬 →̇ 𝒦₀ ℛ) (g : 𝒫 →̇ 𝒦₀ 𝒬)
  → trans (trans f ∘' g) ≈̇ trans f ∘' trans g
trans-assoc {𝒫} {𝒬} {ℛ} f g = proof-≈̇ aux
  where
  aux : (k : 𝒦₀ 𝒫 ₀ Γ) → trans (trans f ∘' g) .apply k K-≋[ ℛ ] (trans f ∘' trans g) .apply k
  aux (return x)      = trans f .pres-≋ (g .pres-≋ ≋[ 𝒫 ]-refl)
  aux (dead x)        = dead
  aux (branch x k k') = branch (aux k) (aux k')

trans-unit-right : {𝒫 : Psh} → trans iden ≈̇ id' {𝒦₀ 𝒫}
trans-unit-right {𝒫} = proof-≈̇ aux
  where
  aux : (p : 𝒦₀ 𝒫 ₀ Γ) → trans {𝒫} iden .apply p K-≋[ 𝒫 ] p
  aux (return x)      = return ≋[ 𝒫 ]-refl
  aux (dead x)        = dead
  aux (branch x k k') = branch (aux k) (aux k')

trans-unit-left : {𝒫 𝒬 : Psh} → (f : 𝒫 →̇ 𝒦₀ 𝒬) → trans f ∘' iden ≈̇ f
trans-unit-left {𝒫} {𝒬} f = proof-≈̇ λ p → K-≋-refl _

CS : CoverSystem
CS = record
  { T₀               = 𝒦₀
  ; iden             = iden
  ; trans            = trans
  ; trans-pres-≈     = trans-pres-≈
  ; trans-assoc      = trans-assoc
  ; trans-unit-right = trans-unit-right
  ; trans-unit-left  = trans-unit-left
  }
