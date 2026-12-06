module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Herbert Batte, Florian Luca, "On the
   Largest Prime factor of the k-generalized Lucas numbers", arXiv:2311.13047,
   https://arxiv.org/abs/2311.13047. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_13047.Defs
import Mathlib.Tactic
import Papers.arxiv_2311_13047.SmallKBatch
import Papers.arxiv_2311_13047.SmallKCore

/-!
# Certified 5D LLL Bounds ($n \le 620$) for $419 \le k \le 448$

Verifies 5-dimensional inhomogeneous LLL certificates for $419 \le k \le 448$ using
`checkFiveDBatch` and `smallK_range_le_620_of_batch` from `SmallKBatch.lean`.
-/

public section

namespace Papers.arxiv_2311_13047

private def certs_419_448 : List FiveDCert := [
  { k := 419, b := 715, Q := 733, N := 1,
    uLo :=
      0x3ffffffffffffff * radix256 +
        0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe,
    uHi :=
      0x400000000000000 * radix256 +
        0x3,
    w0 :=
      (((0x8aca959ac801d3 * radix256 +
           0xd6f66b79ed463c0bec6b21573b149b1d4d9e257ead705a61ede3aecc9c1ae78f) * radix256 +
         0x41488c95eef9c2755eddaa93ef7ad566cb6607251110944aedc694df284e6fcd) : ℤ),
    w1 :=
      (((0xdbfaa4d61556dc * radix256 +
           0xd7ddf5fd367c2b2809891b7239fbea5e93635f454237a92c6a40486aabf922d7) * radix256 +
         0xf97113c584b665d4ef6656ba0846d19b481214abbed15e622ba388a090ff256f) : ℤ),
    w2 :=
      (((0x14243764e25aba8 * radix256 +
           0xc3d1a8edc96ac4b0061ac64f23ddece447a7c0cde9d2c8bf70153a98fddefb02) * radix256 +
         0x136e92a853b365d09a249f9c72127ad747f2b80b738eb7d15d3b77a43820dc3d) : ℤ),
    w3 :=
      (((0x185a2f602bdfbb2 * radix256 +
           0xc8b2c0f0242d441bffb39d528ab563ba1b04885764b4cf6dc8110a7e3e3200e5) * radix256 +
         0x5b3bb00d9a18610d144a4788a1a725f7076ed41788fe165217095b863bf22b1d) : ℤ),
    w4 :=
      (((0x8aca959ac801d3 * radix256 +
           0xd6f66b79ed463c0bec6b21573b149b1d4d9e257ead705a61ede3aecc9c1ae78f) * radix256 +
         0x41488c95eef9c2755eddaa93ef6e51aa072f5a9396438adc4a734cc0f0277a74) : ℤ),
    q :=
      -(((0x51300f3b4d5509 * radix256 +
            0xe78a834935ef1c1d1dfa1afee74f4145c539c694c74eca7c5c999e0fde3b48) * radix256 +
          0xb828872f95bca35f9088ac262d2a66c682fe424f3778ced5121454f0cd6eb47d) : ℤ),
    nUb := (0x4ef862286c66ba9da4778cd58311413bf68 : ℤ) },
  { k := 420, b := 715, Q := 733, N := 1,
    uLo :=
      0x1ffffffffffffff * radix256 +
        0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe,
    uHi :=
      0x200000000000000 * radix256 +
        0x3,
    w0 :=
      -(((0xae26c473fbf6d9 * radix256 +
            0x955268edd711125ede32e1a8aea72219ff4fcab9c3039317f78412eb4769c3f4) * radix256 +
          0xfbb9620a7d14578705e17c4c22039a961d0d177b10c74d26cd9851312c03ff8b) : ℤ),
    w1 :=
      -(((0x1140603b63681f8 * radix256 +
            0xf90fa03e610c02f5548471ee6d94f93172c06314eb5456bf45480d8c8d057e9) * radix256 +
          0xbc1279733037685cc23fcc8da929dad6b7e5211f768afc73d6df695e29066f21) : ℤ),
    w2 :=
      -(((0x1945dfaebe1a7f1 * radix256 +
            0x54e7b282ed50027bcadad4168aef6bd8dab7edf69d3dc2516529b0403cc8336a) * radix256 +
          0xd619b82a9f9015885890123f8e918e16f20c9f549d9be43a0be43def52e2efc0) : ℤ),
    w3 :=
      -(((0x1e8e7a6c7b33b38 * radix256 +
            0xbbf036ba5bbb101d880f9c81cb500bae87f035555911f926607328465d94cd5a) * radix256 +
          0xb11c28b58f9403bf9a996cd17fb8ec33189c682e146f7481faecfb1255966808) : ℤ),
    w4 :=
      -(((0xae26c473fbf6d9 * radix256 +
            0x955268edd711125ede32e1a8aea72219ff4fcab9c3039317f78412eb4769c3f4) * radix256 +
          0xfbb9620a7d14578705e17c4c21fbc09b69fed36893e00ac256902f14358c8d93) : ℤ),
    q :=
      (((0x65df3f423a8b1e * radix256 +
           0x7a3e91160effadd07715657638322d7917dc3b778bb1b253fcd06ded816693f4) * radix256 +
         0xc0591768b32310d5bc5e504193f58d9abc73c3ce2dbbabe09236c0186f380b33) : ℤ),
    nUb := (0x504c8e1f09d2ea7d7c3f02fa399613d5000 : ℤ) },
  { k := 421, b := 715, Q := 733, N := 1,
    uLo :=
      0xffffffffffffff * radix256 +
        0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe,
    uHi :=
      0x100000000000000 * radix256 +
        0x3,
    w0 :=
      -(((0x43304fe89b1c374 * radix256 +
            0x104b373647da462be01b67fbaddbbd6fdcfb91eccc1c3fe4c00db7e42cfee95c) * radix256 +
          0xc896f9d1001bb95d1fab0442f9345f09205107fb8a0e6e8e007109c4a644d599) : ℤ),
    w1 :=
      -(((0x6a7dd9890bd00f7 * radix256 +
            0x2efc50ce0ca993e1c4c235bfe9bc17968ec17adf36ada8a1fb4ef681aab7b779) * radix256 +
          0xcc239a500f8535c5f603a847f2aa763c118faee6cb354c4441f45c7e218fdbe4) : ℤ),
    w2 :=
      -(((0x9c01e354582bed5 * radix256 +
            0x7e3d0b910c305fe2eb85cb27050e74adfe3e39fc7989d2ab70d54fe9c505dbd2) * radix256 +
          0x49dbbdd5eba76def220c7e8c363c3d3c8ebbd1f3ad6bbbdf2964eade04b6eeb7) : ℤ),
    w3 :=
      -(((0xbc9f61864fa3e8f * radix256 +
            0x9017bb561686aea357690dc9ea0d5f8d4a5a73427de9cc4bb87cd8f4c3aeae49) * radix256 +
          0xcd3eb14bcdb17837955d04fb543f70cddffdc3b88b6e511ddc69a122fb182442) : ℤ),
    w4 :=
      -(((0x43304fe89b1c374 * radix256 +
            0x104b373647da462be01b67fbaddbbd6fdcfb91eccc1c3fe4c00db7e42cfee95c) * radix256 +
          0xc896f9d1001bb95d1fab0442f91c23559ab264d0b1809a0e02b5ed11975dba0e) : ℤ),
    q :=
      (((0x274d89a070b3d83 * radix256 +
           0x1eb11997c4cf4db5e4a6cdc43be05a26b1c5e8f26a9168bd3b413e9d7db8ce1d) * radix256 +
         0x38ca07f0f697c68d658a4052117ba2022042a52be6fb9b28b84ece48540119e) : ℤ),
    nUb := (0x51a59f1141500616511ff905b5215a35eff : ℤ) },
  { k := 422, b := 715, Q := 733, N := 1,
    uLo :=
      0x7fffffffffffff * radix256 +
        0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe,
    uHi :=
      0x80000000000000 * radix256 +
        0x3,
    w0 :=
      -(((0x4d47c60565dd467 * radix256 +
            0x4f34de76b5a1d6f99df16266cb1814c9f1d2d46909c80f224813148553746a34) * radix256 +
          0x287efd5a745a76bced82fc0a1e812143e4ac183f6b9dea262c1acafe69edea29) : ℤ),
    w1 :=
      -(((0x7a7c8a05d9513c0 * radix256 +
            0xfe0c16eb4f56e6ca7085104d8aa72855cd5a70e76f7b7b5edcf6523f840b42a7) * radix256 +
          0xaaee53ebb0fedb648a7ecc312df7799b40ea07173e049f520dce7c9a64a9cdb) : ℤ),
    w2 :=
      -(((0xb3707fe3139e251 * radix256 +
            0x8e437b04d636ea3f7bb40ada8e3c845e55c9209153b1fb60a01057e216f2f519) * radix256 +
          0xe34a06ecebbe50703d208e642fdd13003ee50e90eb05133076732e5948759eb2) : ℤ),
    w3 :=
      -(((0xd8f412ef8ee36e7 * radix256 +
            0x568f59185da743472a097d00b14a45cd7afe81aabb9f8f3ca601e13f60fd152e) * radix256 +
          0x33972899824dccee0a7bf577ac0aae91b1a491cc110fdb13d060609b89e7af56) : ℤ),
    w4 :=
      -(((0x4d47c60565dd467 * radix256 +
            0x4f34de76b5a1d6f99df16266cb1814c9f1d2d46909c80f224813148553746a34) * radix256 +
          0x287efd5a745a76bced82fc0a1e7331856e522954de6770c5dbf8ecafe50255d8) : ℤ),
    q :=
      (((0x2d34c4007373f59 * radix256 +
           0xaed7387499b50fd0d293ade6bf8f138bdb879c7e65b36c3c94e33dba3096d872) * radix256 +
         0xe22fe7e446b576f95b24f0b90b3705907e25dc08dbe4aeb2519ce0d877e2d626) : ℤ),
    nUb := (0x5303a3fbe692f916080e2db9052d985a5e0 : ℤ) },
  { k := 423, b := 715, Q := 733, N := 1,
    uLo :=
      0x3fffffffffffff * radix256 +
        0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe,
    uHi :=
      0x40000000000000 * radix256 +
        0x3,
    w0 :=
      -(((0x428ef411fc405f5 * radix256 +
            0xc5682703d102a5bb2be8431966dd080349ef6dea79745ef52e9c3daa25b4a6fe) * radix256 +
          0x5c7cf9f62a4e764355119aaf273f4d022c0d5bce476067117df4b718bcead2da) : ℤ),
    w1 :=
      -(((0x697e1a2919a722d * radix256 +
            0x4da99219e8bf7fe77c77d694568d595fba7e7f7fdf17024673517f1a1ad8c660) * radix256 +
          0x9c748ceb1ed31ffd94bd387e93a3fd7832918678910670213b35808a1ac434f5) : ℤ),
    w2 :=
      -(((0x9a8b397fc112201 * radix256 +
            0xc91c7830ca51a2143e4f011d2e849af32b99c5b9bbeed055b9e352dcc2f96c25) * radix256 +
          0x935c040d8e04a4d434c6b2c8df0ddd4eb40d5b74470bff0ad9c49deaca08006f) : ℤ),
    w3 :=
      -(((0xbada63c2e525d94 * radix256 +
            0x61230ef78f4bc54ee18e1d8488b28c85ac969a7082acf2f4ceaf82d05140052f) * radix256 +
          0x357f88ef3c25e069fb7ae841ddd9ae06209aeecdd278cc4245f623b629c50798) : ℤ),
    w4 :=
      -(((0x428ef411fc405f5 * radix256 +
            0xc5682703d102a5bb2be8431966dd080349ef6dea79745ef52e9c3daa25b4a6fe) * radix256 +
          0x5c7cf9f62a4e764355119aaf27394ca1f476d0fab8fb8c8c8ebbb48f728735c0) : ℤ),
    q :=
      (((0x26ef26171d66c37 * radix256 +
           0x88416b1617bcda2c508f937aefb0515c708f119565a2a35144b5416ff5241f62) * radix256 +
         0x3ff792f4f484a9ba3fab9dcf76414e915e8ef4f79b5fc780d64449b59adeded4) : ℤ),
    nUb := (0x5466ac006e15976e1883486d2eea17061b7 : ℤ) },
  { k := 424, b := 715, Q := 733, N := 1,
    uLo :=
      0x1fffffffffffff * radix256 +
        0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe,
    uHi :=
      0x20000000000000 * radix256 +
        0x3,
    w0 :=
      (((0x4f593166a708984 * radix256 +
           0xc2087e0d5b92e78fb7514d2c021e662387ed1eae537fb8b0aa4b0b5c288d40b) * radix256 +
         0x54803cf94faabd10b713df563d6238990726f2f526a7caad3b4cc9391b12d286) : ℤ),
    w1 :=
      (((0x7dc3a62d7b2d3e2 * radix256 +
           0xb288c7c847061d4c447211172e291cf6a7e3e05bd6cd72ef39480208adf85642) * radix256 +
         0x5fa069569a352c1426479c51e84b2710a9972e9d52e0e8a970e6aa9996f85b9a) : ℤ),
    w2 :=
      (((0xb83dc60178b8027 * radix256 +
           0x135a2050442848cc26f018a7daea3aa90c395ee01e7fb1bea6a57f9cbf738d1d) * radix256 +
         0x4421a94337c73ec19ce5ded00633ffeadaa5ae1d27bb43a8a756189124433ea6) : ℤ),
    w3 :=
      (((0xdec2579f4a8ecde * radix256 +
           0x697f93dd5db0c16709d08f5b589ba51f1b8aec1181b9f4beb1e872e3fc50e8a1) * radix256 +
         0xb78b357ce71d67bae69424aef5aa48048212c8d414635f4f4a644e597b321eb3) : ℤ),
    w4 :=
      (((0x4f593166a708984 * radix256 +
           0xc2087e0d5b92e78fb7514d2c021e662387ed1eae537fb8b0aa4b0b5c288d40b) * radix256 +
         0x54803cf94faabd10b713df563d5ea4cb15f78bf2df4f6f6cba11abe64c56df14) : ℤ),
    q :=
      -(((0x2e6a74c6d424a5e * radix256 +
            0xa6683fe7714ceed348fcfc446e0736946f650e70f19577642ea35152eb6f8237) * radix256 +
          0xb202c5d4a8a6f036f33bcfbb0cd62ae90d991be5ac2169111f883705624db2f) : ℤ),
    nUb := (0x55cec665301093de7823df95bd595480000 : ℤ) },
  { k := 425, b := 715, Q := 733, N := 1,
    uLo :=
      0xfffffffffffff * radix256 +
        0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe,
    uHi :=
      0x10000000000000 * radix256 +
        0x3,
    w0 :=
      -(((0xd1e6f53ebc8296 * radix256 +
            0x9b99446586dc0559f1dc43ee20183495e0e58740c7c4f3d8a2ee8ee545b08566) * radix256 +
          0x1eb9b8f82bbf1edfb17a263959950271528a91d2f1ff4dc3c1d08886dd7759bd) : ℤ),
    w1 :=
      -(((0x14cafe4b52f1a4d * radix256 +
            0xb8cd0f1532ec935fb6fe7407569ba738b88379b1d3ea17fc8e2af98383c59ac) * radix256 +
          0xfa8f48eca110ccb73cec5d5a0f9eda7fe62361211c0329f28019de2e6fc43584) : ℤ),
    w2 :=
      -(((0x1e760b568da12bc * radix256 +
            0x5463f53f091643256e4dbdb68a84bad97a2bec2610728f861b78216e944681f2) * radix256 +
          0xf058749c5fa426d7b5db933abc917d9184f88e149b185f2a1e68320cdff287c5) : ℤ),
    w3 :=
      -(((0x24d45194aac254f * radix256 +
            0xce3f3344bd665f2a981c5aa6ca3f3a4865f27745f88834a1c7c093083d1a49c3) * radix256 +
          0xde1b89a154d5127ec885f1786d544ba70e3d43c56bd8d500c8819c923a1dae32) : ℤ),
    w4 :=
      -(((0xd1e6f53ebc8296 * radix256 +
            0x9b99446586dc0559f1dc43ee20183495e0e58740c7c4f3d8a2ee8ee545b08566) * radix256 +
          0x1eb9b8f82bbf1edfb17a26395994b6bc8877863cbda1b717ec6b73995361d2e8) : ℤ),
    q :=
      (((0x7ac8ef767297b6 * radix256 +
           0x6ff38c8bcc52c3dc0993a352555185ddaaa2b05a5579ada725f420b2f28bd446) * radix256 +
         0xdbd58ff47551add78b723720b686d68c35b545f749ddf53866828dd78dd778c8) : ℤ),
    nUb := (0x573c0295abc6ea857a1b84cdd3f52be9d66 : ℤ) },
  { k := 426, b := 715, Q := 733, N := 1,
    uLo :=
      0x7ffffffffffff * radix256 +
        0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe,
    uHi :=
      0x8000000000000 * radix256 +
        0x3,
    w0 :=
      -(((0x814f660f17ce88 * radix256 +
            0x5108572f4cff55c6bed311f526463123144521d3f531717118cf35264474e3ca) * radix256 +
          0x1b77302db35d4415185dd9838b3dadaa0edd5e9f8b5c6eaed2073236cbb086e1) : ℤ),
    w1 :=
      -(((0xccf3a541c63c10 * radix256 +
            0x4752bbbaa69119f973b9af654acfad2ababcad0d11557b7ff824db4781be588c) * radix256 +
          0x671a3f122da61a4b6458d6ffd989a3c23651e5f7eead0308e72a950a76f568de) : ℤ),
    w2 :=
      -(((0x12c3fb61e8230c3 * radix256 +
            0xc2ed89f194d00223bc2a5a83cc7d8ddbe5ea1b62ab4c4534cb27adea472fd810) * radix256 +
          0x22257ca2bc298fb611c9813801deda9a3cbeb9980aef809c0823c5f5cfbfd142) : ℤ),
    w3 :=
      -(((0x16b04fd3b5a0c1e * radix256 +
            0x6c2c71fc89c539cbc60d510cdce7ef9bfbec8430d50dcad4eabbf95c59cf5d29) * radix256 +
          0xabd9fb2ad487f9d0a9cc92c2b8f1a9f923c4911ddf5ab5c724c02728d564bb4e) : ℤ),
    w4 :=
      -(((0x814f660f17ce88 * radix256 +
            0x5108572f4cff55c6bed311f526463123144521d3f531717118cf35264474e3ca) * radix256 +
          0x1b77302db35d4415185dd9838b3d96584b5faaa69e402c2678c68979bce10867) : ℤ),
    q :=
      (((0x4ba43f32ae6d87 * radix256 +
           0xf64a648b5991c432b4e69d7024897c07a6778b391c240a0edf55a6213d4974c2) * radix256 +
         0x4ba30ee47a48d6364bfafd7c4e728dbe03d20a4e206ab00075254e5fd8a931e4) : ℤ),
    nUb := (0x58ae7022cb22f0de3324beca7b5c0cd1120 : ℤ) },
  { k := 427, b := 715, Q := 733, N := 1,
    uLo :=
      0x3ffffffffffff * radix256 +
        0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe,
    uHi :=
      0x4000000000000 * radix256 +
        0x3,
    w0 :=
      (((0x814f660f17ce88 * radix256 +
           0x5108572f4cff55c6bed311f526463123144521d3f531717118cf35264474e3ca) * radix256 +
         0x1b77302db35d4415185dd9838b3dadaa0edd5e9f8b5c6eaed2073236cbb086e1) : ℤ),
    w1 :=
      (((0xccf3a541c63c10 * radix256 +
           0x4752bbbaa69119f973b9af654acfad2ababcad0d11557b7ff824db4781be588c) * radix256 +
         0x671a3f122da61a4b6458d6ffd989a3c23651e5f7eead0308e72a950a76f568de) : ℤ),
    w2 :=
      (((0x12c3fb61e8230c3 * radix256 +
           0xc2ed89f194d00223bc2a5a83cc7d8ddbe5ea1b62ab4c4534cb27adea472fd810) * radix256 +
         0x22257ca2bc298fb611c9813801deda9a3cbeb9980aef809c0823c5f5cfbfd142) : ℤ),
    w3 :=
      (((0x16b04fd3b5a0c1e * radix256 +
           0x6c2c71fc89c539cbc60d510cdce7ef9bfbec8430d50dcad4eabbf95c59cf5d29) * radix256 +
         0xabd9fb2ad487f9d0a9cc92c2b8f1a9f923c4911ddf5ab5c724c02728d564bb4e) : ℤ),
    w4 :=
      (((0x814f660f17ce88 * radix256 +
           0x5108572f4cff55c6bed311f526463123144521d3f531717118cf35264474e3ca) * radix256 +
         0x1b77302db35d4415185dd9838b3da2012d1e84a314ce4d6aa566ddd84448c7a4) : ℤ),
    q :=
      -(((0x4ba43f32ae6d87 * radix256 +
            0xf64a648b5991c432b4e69d7024897c07a6778b391c240a0edf55a6213d4974c2) * radix256 +
          0x4ba30ee47a48d6364bfafd7c4e5f4d93f76222cfb86bc37171c4acf8495ec92e) : ℤ),
    nUb := (0x5a261ec326a53c96f331d98cdf8a9c93fbe : ℤ) },
  { k := 428, b := 715, Q := 733, N := 1,
    uLo :=
      0x1ffffffffffff * radix256 +
        0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe,
    uHi :=
      0x2000000000000 * radix256 +
        0x3,
    w0 :=
      (((0x26efbd830887408 * radix256 +
           0x489762b10fc62854ec6b31bc66b58b61d91ef791ee913b4c38f9e2dcb8ff2f70) * radix256 +
         0x598a53c003b29035bd5814e8da7c2ef2c454d839ea67d7847bd1bdc31ac7f832) : ℤ),
    w1 :=
      (((0x3db67e9b99b28f6 * radix256 +
           0x54c9deeebb3f293eb65dad284cb010a40c60e0b601a92c98ab6f8b92688cd0b5) * radix256 +
         0x67c2a4869facd8b96675de0ce42c3412f536793124dfed94dc86164b17747ce5) : ℤ),
    w2 :=
      (((0x5a68604ea815bce * radix256 +
           0xca37bd6a46889f4f7b29db8e933b5f9ec85c33a167494cfaa03012240390a593) * radix256 +
         0xd146d7fa4bdfe67add9d0af582bc0db46ca8b09bc39da25d108c65e4e34772a2) : ℤ),
    w3 :=
      (((0x6d4efc17d5e7817 * radix256 +
           0x6a5c50d138bf31cf291ab4470d74b7a890c27e09f434eb6eefc494fcf9cfacbb) * radix256 +
         0x629edb8a6329a6186159924aaff525f5cc63b6257b05a1521c6101e00f601749) : ℤ),
    w4 :=
      (((0x26efbd830887408 * radix256 +
           0x489762b10fc62854ec6b31bc66b58b61d91ef791ee913b4c38f9e2dcb8ff2f70) * radix256 +
         0x598a53c003b29035bd5814e8da7c12dc8feb4600b101c5911f9a79670957ea6e) : ℤ),
    q :=
      -(((0x16c6c118912b4ee * radix256 +
            0xc327c3dab7900e9c9f27b6be5fa85423341e9241317f14c7275a8b5af8da145) * radix256 +
          0xe3850c69bfa4883a91dc92409deb8b6ac6bc373008544616099ad9e50a8bd9a) : ℤ),
    nUb := (0x5ba31e5349a592a965ab752f37251b37000 : ℤ) },
  { k := 429, b := 715, Q := 733, N := 1,
    uLo :=
      0xffffffffffff * radix256 +
        0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe,
    uHi :=
      0x1000000000000 * radix256 +
        0x3,
    w0 :=
      -(((0x202fbaa9b113431 * radix256 +
            0x6387566aa03f89733b4e040de6191e426b23070dc4a325aa382f30412d92c8b9) * radix256 +
          0x6a1220bab5d0350a9ffead4d2f19aa2446934a6bf8131a42090e08c4a27da417) : ℤ),
    w1 :=
      -(((0x3303a96697a7d85 * radix256 +
            0x81c1d2c929689f42bf76da4653e38aa06654fd52d474313a1a8f640cb1ec378) * radix256 +
          0x5d56d79fc98eb7d72e11be6e62e538086532fa066940e6999ab26b26074e5458) : ℤ),
    w2 :=
      -(((0x4abc0f012ee2484 * radix256 +
            0xd87e34b4d16645665cd0280e70d551dc2ba856122080f03d3e66ac1587d1d809) * radix256 +
          0xe21ccdbf6fa751c5005c10614f6f3b50889b12042bce0ae91d096e7b2681f44e) : ℤ),
    w3 :=
      -(((0x5a5bd81ce1b2e02 * radix256 +
            0xe81e898d3a5cd4335ef70ded3f07eb00dfcf377539d7b087dece9099a73f94e3) * radix256 +
          0xbda3d5de09acece85c1e0b8352d2e1dcfd68e8a144d7bf361bfa31d61bccf963) : ℤ),
    w4 :=
      -(((0x202fbaa9b113431 * radix256 +
            0x6387566aa03f89733b4e040de6191e426b23070dc4a325aa382f30412d92c8b9) * radix256 +
          0x6a1220bab5d0350a9ffead4d2f199e886bed3ad22b41e3f7c51e9e7aa310e3d1) : ℤ),
    q :=
      (((0x12d3eebce694953 * radix256 +
           0xa494c6c1f2570080f0a969967f251a679b4248c768a41d696979c5ff9d8bfabe) * radix256 +
         0xf344b6e513be82cc8e13112133dee6fb33645a9a7888481e20aaddb5c4bbcf96) : ℤ),
    nUb := (0x5d257ed5f6e6101de939bba70b53e545c95 : ℤ) },
  { k := 430, b := 715, Q := 733, N := 1,
    uLo :=
      0x7fffffffffff * radix256 +
        0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe,
    uHi :=
      0x800000000000 * radix256 +
        0x3,
    w0 :=
      (((0xcd58da0daf69e4 * radix256 +
           0xac05c67d1a6a10c81cf53314200b82b11afc55877ad02a9af734821bc9edc6df) * radix256 +
         0xa58280ab314f8fdaaea229dbb32944157046f01103d043129e5bf7f5bf1632f4) : ℤ),
    w1 :=
      (((0x14577a8a4b9b639 * radix256 +
           0xe80def40f8e19b246a1d506a7dfe17f4cc99d0786ea86ed095ed93cd03d3516b) * radix256 +
         0x88107625b0b39a28ac3396f244ad6c4c5932edd9f47cf2f66b9e610c99fcc4e5) : ℤ),
    w2 :=
      (((0x1dccd180625a522 * radix256 +
           0x73755dedefd31e0a47a8c12ebf07d9f3dbe11ae398593b9e305902621277c24c) * radix256 +
         0xdb46c8ea1e8ec2f8c1ee5c7ad25b722d71f587d36dc851dca9460a757cbb3097) : ℤ),
    w3 :=
      (((0x2407b6cbd89e833 * radix256 +
           0x5ad3ad5d6fdeca96232ca846667053ffa702eb965f892be30305ea3f7baa2028) * radix256 +
         0xe8e9ea66a33d3afe21bdd2a26fef66e8124effbe1a741a64323e4a85b767a4) : ℤ),
    w4 :=
      (((0xcd58da0daf69e4 * radix256 +
           0xac05c67d1a6a10c81cf53314200b82b11afc55877ad02a9af734821bc9edc6df) * radix256 +
         0xa58280ab314f8fdaaea229dbb32941c4eea232e6ec95497cb774a0060cfe9a8b) : ℤ),
    q :=
      -(((0x781ece970a4c55 * radix256 +
            0x3c0828c3de778a5c4d281d565df29543b19d7af0f3d844359eb911b139e58a8b) * radix256 +
          0xe28df57a7f640a4dfd916d169188060a27cc0119bf87a34fe066fb2f5efc2eaf) : ℤ),
    nUb := (0x5ead50746d78bde3b00d25d797b66c5bd60 : ℤ) },
  { k := 431, b := 715, Q := 733, N := 1,
    uLo :=
      0x3fffffffffff * radix256 +
        0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe,
    uHi :=
      0x400000000000 * radix256 +
        0x3,
    w0 :=
      -(((0x135a2d08d61ca4c * radix256 +
            0xb7818fed85d578ab1e58d0f9c60d9b915026b18649d2fb0f40faae2563a501d9) * radix256 +
          0xc48fa00f8480a52ff15c83717bf0660ed64c5a5af442d72f6ab210cee3677123) : ℤ),
    w1 :=
      -(((0x1eac2edc4c0c74b * radix256 +
            0x200e2deb99b4eecfc1da1d39e74020b539cb7f5cbe9ed4430bbb6273c74b720c) * radix256 +
          0xd546617a18db1dae81de277c1e37cbbc0c000c2c74c3f3a32f140a196d518f73) : ℤ),
    w2 :=
      -(((0x2cef3d80cc87f62 * radix256 +
            0x6508d6c6e193275c152766dfb1cd77e84fc73b2e8827b49f0e0da9b3755a15bd) * radix256 +
          0x6d604d551188ecc3e6db3e67d13c92316a58a30be05b90c73c36405a9c6c3b7) : ℤ),
    w3 :=
      -(((0x3654215109145cf * radix256 +
            0x8d4adc2fca7e099d3bca65a6d897970138cc4bdeda4e84a4dbc8a65a2b9574bb) * radix256 +
          0xbcbaebf3a309afad5dfc4db0b062f276155699a186bd4b1bb7c7f38b961591bf) : ℤ),
    w4 :=
      -(((0x135a2d08d61ca4c * radix256 +
            0xb7818fed85d578ab1e58d0f9c60d9b915026b18649d2fb0f40faae2563a501d9) * radix256 +
          0xc48fa00f8480a52ff15c83717bf06450207535098cac0667cd29e2343c980d46) : ℤ),
    q :=
      (((0xb5201d375efcfe * radix256 +
           0x688c9dfe13df7624a3814c4021328523e9a4cdd674cbd933cac0b44e63a67033) * radix256 +
         0x10b6c16a945a787e9081a40aa24a51af07f58420f5b560098d1558408684abb5) : ℤ),
    nUb := (0x646990297516b6f214d03395f3a97c50734 : ℤ) },
  { k := 432, b := 715, Q := 733, N := 1,
    uLo :=
      0x1fffffffffff * radix256 +
        0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe,
    uHi :=
      0x200000000000 * radix256 +
        0x3,
    w0 :=
      -(((0x1a1a2fe22d90a23 * radix256 +
            0x9c919c33f55c178ccf75fea846aa08b0be22a20a73c110b141c560c0ef116890) * radix256 +
          0xb407d314d263005b0eb5eb0d2752eadd540de828e6979471dd75c5cd5bb1c53e) : ℤ),
    w1 :=
      -(((0x295f04114e172bc * radix256 +
            0x6cbbefadc25d8e1a4c405cbdceb1f8af3fc7103d9300bdc81581f7c564b97f49) * radix256 +
          0xdfb22e60eef93e90ba42471a9f7ec7c69c038b573062fa9e70e7b53e7d77b800) : ℤ),
    w2 :=
      -(((0x3c9b8ece45bb6ac * radix256 +
            0x56c25f7c56b5814533811a5fd43385aaec7b18bdcef0115c6fd70fc1f118e346) * radix256 +
          0xf6000f102d5123821baeae7ab0609b86fab328c855d5508067465b6f668c420b) : ℤ),
    w3 :=
      -(((0x4947454bfd48fe4 * radix256 +
            0xf88a373c8e0673905ee0c00a70463a8e9bf927394abbf8becbeaabd7e258c93) * radix256 +
          0x61b5f19ffc8668dd6337d4780d85368ee4516725bceb2d37b82ec39589a8afa5) : ℤ),
    w4 :=
      -(((0x1a1a2fe22d90a23 * radix256 +
            0x9c919c33f55c178ccf75fea846aa08b0be22a20a73c110b141c560c0ef116890) * radix256 +
          0xb407d314d263005b0eb5eb0d2752e9b011307e4fd8cff1b8216c27838720aa7c) : ℤ),
    q :=
      (((0xf44d42f2086898 * radix256 +
           0xd02a5379cd01768d7cca5e158807effe81a46e331f3fad16d3bc970475a816b9) * radix256 +
         0x2baa5b4c1c963e35ab8c5c0d782dd68b2c3e4a7b153183e88241455b9150865d) : ℤ),
    nUb := (0x660df8dc9287b9a79bf518de5bbe9800000 : ℤ) },
  { k := 433, b := 715, Q := 733, N := 1,
    uLo :=
      0xfffffffffff * radix256 +
        0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe,
    uHi :=
      0x100000000000 * radix256 +
        0x3,
    w0 :=
      -(((0x1a1a2fe22d90a23 * radix256 +
            0x9c919c33f55c178ccf75fea846aa08b0be22a20a73c110b141c560c0ef116890) * radix256 +
          0xb407d314d263005b0eb5eb0d2752eadd540de828e6979471dd75c5cd5bb1c53e) : ℤ),
    w1 :=
      -(((0x295f04114e172bc * radix256 +
            0x6cbbefadc25d8e1a4c405cbdceb1f8af3fc7103d9300bdc81581f7c564b97f49) * radix256 +
          0xdfb22e60eef93e90ba42471a9f7ec7c69c038b573062fa9e70e7b53e7d77b800) : ℤ),
    w2 :=
      -(((0x3c9b8ece45bb6ac * radix256 +
            0x56c25f7c56b5814533811a5fd43385aaec7b18bdcef0115c6fd70fc1f118e346) * radix256 +
          0xf6000f102d5123821baeae7ab0609b86fab328c855d5508067465b6f668c420b) : ℤ),
    w3 :=
      -(((0x4947454bfd48fe4 * radix256 +
            0xf88a373c8e0673905ee0c00a70463a8e9bf927394abbf8becbeaabd7e258c93) * radix256 +
          0x61b5f19ffc8668dd6337d4780d85368ee4516725bceb2d37b82ec39589a8afa5) : ℤ),
    w4 :=
      -(((0x1a1a2fe22d90a23 * radix256 +
            0x9c919c33f55c178ccf75fea846aa08b0be22a20a73c110b141c560c0ef116890) * radix256 +
          0xb407d314d263005b0eb5eb0d2752ea46b29f333c5fb3c314ff70f6a8716937dd) : ℤ),
    q :=
      (((0xf44d42f2086898 * radix256 +
           0xd02a5379cd01768d7cca5e158807effe81a46e331f3fad16d3bc970475a816b9) * radix256 +
         0x2baa5b4c1c963e35ab8c5c0d782cda50db88abc13662466768de698b43d3c9f1) : ℤ),
    nUb := (0x67b842c656b9abaa6d50ef720a71e26276a : ℤ) },
  { k := 434, b := 715, Q := 733, N := 1,
    uLo :=
      0x7ffffffffff * radix256 +
        0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe,
    uHi :=
      0x80000000000 * radix256 +
        0x3,
    w0 :=
      (((0x34345fc45b21447 * radix256 +
           0x39233867eab82f199eebfd508d5411617c454414e7822162838ac181de22d121) * radix256 +
         0x680fa629a4c600b61d6bd61a4ea5d5baa81bd051cd2f28e3baeb8b9ab7638a7c) : ℤ),
    w1 :=
      (((0x52be08229c2e578 * radix256 +
           0xd977df5b84bb1c349880b97b9d63f15e7f8e207b26017b902b03ef8ac972fe93) * radix256 +
         0xbf645cc1ddf27d2174848e353efd8f8d380716ae60c5f53ce1cf6a7cfaef7000) : ℤ),
    w2 :=
      (((0x79371d9c8b76d58 * radix256 +
           0xad84bef8ad6b028a670234bfa8670b55d8f6317b9de022b8dfae1f83e231c68d) * radix256 +
         0xec001e205aa24704375d5cf560c1370df5665190abaaa100ce8cb6decd188416) : ℤ),
    w3 :=
      (((0x928e8a97fa91fc8 * radix256 +
           0x1f1146e791c0ce720bdc18014e08c751d37f24e729577f17d97d557afc4b1926) * radix256 +
         0xc36be33ff90cd1bac66fa8f01b0a6d1dc8a2ce4b79d65a6f705d872b13515f4a) : ℤ),
    w4 :=
      (((0x34345fc45b21447 * radix256 +
           0x39233867eab82f199eebfd508d5411617c454414e7822162838ac181de22d121) * radix256 +
         0x680fa629a4c600b61d6bd61a4ea5d52406ad1b65464b5786dce6bc75cd1afd1b) : ℤ),
    q :=
      -(((0x1e89a85e410d131 * radix256 +
            0xa054a6f39a02ed1af994bc2b100fdffd0348dc663e7f5a2da7792e08eb502d72) * radix256 +
          0x5754b698392c7c6b5718b81af058b7d0c4ed03dc07117df0da5528214fe24a14) : ℤ),
    nUb := (0x69687f6753e906410c4ccdcca67ddc6c224 : ℤ) },
  { k := 435, b := 715, Q := 733, N := 1,
    uLo :=
      0x3ffffffffff * radix256 +
        0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe,
    uHi :=
      0x40000000000 * radix256 +
        0x3,
    w0 :=
      -(((0x2e805000c28f2c0 * radix256 +
            0xe2a12470da3989b4c41b8fab0ad9ae1d97010b589a535122f48da8f51c6c2eec) * radix256 +
          0x46d8c1f53048587c3ce4504a94bd5a62e40821c8e68dd0325f38664347f6713e) : ℤ),
    w1 :=
      -(((0x49b3e390c4cf165 * radix256 +
            0x797e20748e708a73c25a4151505b1d8bf84459854a8d497e8bacde8bfbc70a3e) * radix256 +
          0xc88b8bc206207d87e1026e340ae3d61db2f8a8b117d28812bb4627fb9d1bedfd) : ℤ),
    w2 :=
      -(((0x6bf8f529ed256f7 * radix256 +
            0x4d42fd0c03b5aef0dc692d704195c61ed73dfb8848ecf76765c9c6e7ebb77d33) * radix256 +
          0x1c5afe05425d1387cfa99c0396d6898d6572d4e392a5f97afcf969109ddb6bf8) : ℤ),
    w3 :=
      -(((0x828ba15cdb83f5b * radix256 +
            0xe349035907220480b8a8db9f4c241b3ea28450e67069fb7007edd0d44d36d76e) * radix256 +
          0x41569386b3dce1a044985220d4a3c6a77e30d1735489b711f7bedf30e772d23d) : ℤ),
    w4 :=
      -(((0x2e805000c28f2c0 * radix256 +
            0xe2a12470da3989b4c41b8fab0ad9ae1d97010b589a535122f48da8f51c6c2eec) * radix256 +
          0x46d8c1f53048587c3ce4504a94bd5a1fcdbd3844c772654c426419c3c989afec) : ℤ),
    q :=
      (((0x1b339390023fea4 * radix256 +
           0x96dcfc03b43700befe3eb1a645816f6e61434e2cb039f85b971f3596df5adb52) * radix256 +
         0x81b2c9ccd5d8250ba41e1de97626ed1d26e1dc34c4460e1fc031b68800f43800) : ℤ),
    nUb := (0x6b1ec069b1765c01f7143fc28a8113603b8 : ℤ) },
  { k := 436, b := 715, Q := 733, N := 1,
    uLo :=
      0x1ffffffffff * radix256 +
        0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe,
    uHi :=
      0x20000000000 * radix256 +
        0x3,
    w0 :=
      (((0x2e805000c28f2c0 * radix256 +
           0xe2a12470da3989b4c41b8fab0ad9ae1d97010b589a535122f48da8f51c6c2eec) * radix256 +
         0x46d8c1f53048587c3ce4504a94bd5a62e40821c8e68dd0325f38664347f6713e) : ℤ),
    w1 :=
      (((0x49b3e390c4cf165 * radix256 +
           0x797e20748e708a73c25a4151505b1d8bf84459854a8d497e8bacde8bfbc70a3e) * radix256 +
         0xc88b8bc206207d87e1026e340ae3d61db2f8a8b117d28812bb4627fb9d1bedfd) : ℤ),
    w2 :=
      (((0x6bf8f529ed256f7 * radix256 +
           0x4d42fd0c03b5aef0dc692d704195c61ed73dfb8848ecf76765c9c6e7ebb77d33) * radix256 +
         0x1c5afe05425d1387cfa99c0396d6898d6572d4e392a5f97afcf969109ddb6bf8) : ℤ),
    w3 :=
      (((0x828ba15cdb83f5b * radix256 +
           0xe349035907220480b8a8db9f4c241b3ea28450e67069fb7007edd0d44d36d76e) * radix256 +
         0x41569386b3dce1a044985220d4a3c6a77e30d1735489b711f7bedf30e772d23d) : ℤ),
    w4 :=
      (((0x2e805000c28f2c0 * radix256 +
           0xe2a12470da3989b4c41b8fab0ad9ae1d97010b589a535122f48da8f51c6c2eec) * radix256 +
         0x46d8c1f53048587c3ce4504a94bd5a4158e2ad06d7001abf50ce400388c01095) : ℤ),
    q :=
      -(((0x1b339390023fea4 * radix256 +
            0x96dcfc03b43700befe3eb1a645816f6e61434e2cb039f85b971f3596df5adb52) * radix256 +
          0x81b2c9ccd5d8250ba41e1de97626b48d860ea6508a5318731c89e25fea433b09) : ℤ),
    nUb := (0x6cdb17a175d2e8498f30ec5205f8ca1ca00 : ℤ) },
  { k := 437, b := 715, Q := 733, N := 1,
    uLo :=
      0xffffffffff * radix256 +
        0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe,
    uHi :=
      0x10000000000 * radix256 +
        0x3,
    w0 :=
      -(((0x14e78bed74020b3 * radix256 +
            0xfa2843d016525ca31fda0ad89cd5b95ec455872d19f82958f55fd84f60faa115) * radix256 +
          0x8ae17c860d88f6f2d2990f72bebfe159d9c39f719292288f8192ed5f059765ee) : ℤ),
    w1 :=
      -(((0x2122002bdaf30dc * radix256 +
            0xf1256c9a30591ae2227c582a22cabb4391fe290b0a20fd2272b33c0271441086) * radix256 +
          0x765da882615d127426be324815dbf35834b32b1c66dbe4c0dd7e52b8a67c8346) : ℤ),
    w2 :=
      -(((0x3089e808b857bdf * radix256 +
            0xff4c2a7d81009674bcc4da94958c4c217206154ba931b2963eb818169b16accb) * radix256 +
          0x96e0c17e6d33d4e28f25365647ebf6acd543531c46c3a0e9ae4f456bdfada9af) : ℤ),
    w3 :=
      -(((0x3aafb0cf770c2bb * radix256 +
            0x89bbc6cd7cc71bb4da8b5674ea611ad61e77c1adc2231e1d0c80fd52da1d9899) * radix256 +
          0x87201f35b3556759b2cd5aa3159bf567574efdb038366ca6080f73846223907b) : ℤ),
    w4 :=
      -(((0x14e78bed74020b3 * radix256 +
            0xfa2843d016525ca31fda0ad89cd5b95ec455872d19f82958f55fd84f60faa115) * radix256 +
          0x8ae17c860d88f6f2d2990f72bebfe1524f9a0a471d2aae468fe32c3413360091) : ℤ),
    q :=
      (((0xc3a743e66f1028 * radix256 +
           0xf6fd28ca1a06be3f02a24d5185f501e4cda8a1ddf028d3c97d5363b310496f70) * radix256 +
         0xeb7c2bfc53d41b81542522d5571c1ecb9c34d11781515d610e560b9a80ee8deb) : ℤ),
    nUb := (0x6e9d970cd0c487eadd0096130f733a686cb : ℤ) },
  { k := 438, b := 715, Q := 733, N := 1,
    uLo :=
      0x7fffffffff * radix256 +
        0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe,
    uHi :=
      0x8000000000 * radix256 +
        0x3,
    w0 :=
      -(((0xa9cb4cd5daed81 * radix256 +
            0xd84a59b2b5d13b473f42637147b0fbf802c224efd2ca6ada6219c15a8ade0eba) * radix256 +
          0x594e81dc85bb41facd34d932e31ea408e02a4fab0cf6f81cfb5ccfb1d4324dd) : ℤ),
    w1 :=
      -(((0x10d1e0a6d0ed862 * radix256 +
            0xa26b45538e12e40f3b1ad1e1d0943153249bfa78fc9f7416ac1fb507a0a7624d) * radix256 +
          0x6b2fb2eb7f98f9c10c5ca248153e5de1f51bdbe079abc4faa8e163320de3e3e4) : ℤ),
    w2 :=
      -(((0x18a3ff205b75351 * radix256 +
            0x80e84bc268ae648d2e6de461f92b2526f7f39ebd1fca3162be386af1a1813b6e) * radix256 +
          0xae2c34b759ab6381ef938bcc7717fa4e855eae8ccdd4fcf1b8d4ff8f0e9e6185) : ℤ),
    w3 :=
      -(((0x1dcac2394f1945b * radix256 +
            0x14ea98a6218a8b2313a1d87c0ffd48b04441487c5ac91cb65d02022e61901967) * radix256 +
          0xd40fdd87ffb41bd684b9112aca75c5fb7faa3c6c1574eb654cee2b28dc1fffe8) : ℤ),
    w4 :=
      -(((0xa9cb4cd5daed81 * radix256 +
            0xd84a59b2b5d13b473f42637147b0fbf802c224efd2ca6ada6219c15a8ade0eba) * radix256 +
          0x594e81dc85bb41facd34d932e31ea3ea416871a9df0f2506060f302bb7c3ad6) : ℤ),
    q :=
      (((0x6352bd9733eae0 * radix256 +
           0xca20eba0d841a8c7fbd86e7088e3355b21d9d58929d5093c4a05f3ad15c95393) * radix256 +
         0x659acacdb73d45a15f8954b4e70c76e329ed63e5e57f63ef5092889556cfaf9b) : ℤ),
    nUb := (0x706650d466014eaaa6db7ebcec5d3ed7c4c : ℤ) },
  { k := 439, b := 715, Q := 733, N := 1,
    uLo :=
      0x3fffffffff * radix256 +
        0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe,
    uHi :=
      0x4000000000 * radix256 +
        0x3,
    w0 :=
      (((0x674b77219b718b3 * radix256 +
           0xe72032ff14f434c568cec6bd6ad819a1ef9578ee7bd460c47c6168df0ef4f034) * radix256 +
         0x12fe1852a5bdf3cb9f8e6274ba08abdf13d13e08aede5972704decea7841238d) : ℤ),
    w1 :=
      (((0xa3b7e6a693a3b45 * radix256 +
           0x41b6682fbf274bba6c1608eaf2ecc5085deae19ca29c1c08dded4412c82ac2b6) * radix256 +
         0x9c450d1aee0513c2dc666c68166541b1a588a09e1cd52febab293f7dd2d07b5c) : ℤ),
    w2 :=
      (((0xefd7d33c372d67d * radix256 +
           0x18e9d8d31fbd8fc9472951131f8cb338288e6d9f1b4170024c133af4d1046bc3) * radix256 +
         0x216a88d1984298703ee4e290fe810f791aca4e569e3a96edef6d17fe0cc6201a) : ℤ),
    w3 :=
      (((0x121fc314fdefad18 * radix256 +
           0x3b6334d969809993383b353772ac08a31f3f1afe482df846bf5a9ccd12fb2e0e) * radix256 +
         0x35bd68bb1b5b0ec3b744edb9f46dbcbad406642acbd4ef64aa9f06bd54e9350d) : ℤ),
    w4 :=
      (((0x674b77219b718b3 * radix256 +
           0xe72032ff14f434c568cec6bd6ad819a1ef9578ee7bd460c47c6168df0ef4f034) * radix256 +
         0x12fe1852a5bdf3cb9f8e6274ba08abd5c3738a7d97104c1c27f1e00bfcbea70f) : ℤ),
    q :=
      -(((0x3c6c6f84f832291 * radix256 +
            0x5a963530aa3316f50347422d8814ab666e5568ae26c7bb44618bdb33b935d282) * radix256 +
          0x8946f4c848471ff73cd809f35c5ca5b5a6e0f8815e199650a7de9b675c77b166) : ℤ),
    nUb := (0x7235574b9822ed1454c1363952cf35d710c : ℤ) },
  { k := 440, b := 715, Q := 733, N := 1,
    uLo :=
      0x1fffffffff * radix256 +
        0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe,
    uHi :=
      0x2000000000 * radix256 +
        0x3,
    w0 :=
      -(((0x39afb3afd6c05a * radix256 +
            0x9f42d6056f0b70fa4db1492406845b6b755e97c3152223ee9a2f16cbd1de6215) * radix256 +
          0xe0d9c44ebfaa1616bef22425934459d32738fc4cdafa276d331d10424d503be1) : ℤ),
    w1 :=
      -(((0x5b6e40f4dbbdda * radix256 +
            0x3582b5d263534235a8595d3ecae525a55db5948cc8eb111db40640d05345846a) * radix256 +
          0x2086e85584853a629fa26469ed078acc0d21e0d4993e286df38890710e53f015) : ℤ),
    w2 :=
      -(((0x85f18abcc36974 * radix256 +
            0x19c5e39d7baa959316dbe3ccebee7e638ad3eef8e3360ff0a3f47869ee5c39cf) * radix256 +
          0xf97c70461d36dec8d1e2b4ef157be5cb726996fae04aec99613a5533f51259ce) : ℤ),
    w3 :=
      -(((0xa1f22e3d37aed7 * radix256 +
            0x6149f86ee13560c027560350b1ecb60d5f680171952832f52d58f5c7ed027e77) * radix256 +
          0xfcecbe5d5fcfcde49d7e33ac884692e6afd8e45bf6d7ee6af287ff2189b21ab6) : ℤ),
    w4 :=
      -(((0x39afb3afd6c05a * radix256 +
            0x9f42d6056f0b70fa4db1492406845b6b755e97c3152223ee9a2f16cbd1de6215) * radix256 +
          0xe0d9c44ebfaa1616bef22425934459d2fd9c5724558d734b76ea0f42b82f6c05) : ℤ),
    q :=
      (((0x21be8d4504fd7f * radix256 +
           0x963fdfccf447d13b5aa8141ac460ca39e856fcc9b3c8ed2f19d72a0481672254) * radix256 +
         0x3fad2406c4db244be0b0404459c331400a0c9623d9c6a1582b9e3522b571bbfd) : ℤ),
    nUb := (0x740abcf0d3f21a381961ddbc89bcee70000 : ℤ) },
  { k := 441, b := 715, Q := 733, N := 1,
    uLo :=
      0xfffffffff * radix256 +
        0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe,
    uHi :=
      0x1000000000 * radix256 +
        0x3,
    w0 :=
      (((0x451a240845b6e6a * radix256 +
           0x1c2c323a33ef1e61e63f37ea411fef36fff9ce84aeaa86c53d880e2ca9654a58) * radix256 +
         0xb899ee7e390dbb911eea7c16bddf898aae79a2d54c26e5f926aebbe5e2c11403) : ℤ),
    w1 :=
      (((0x6d8635b06af40ac * radix256 +
           0x1164b3df794bbb6a57126e3b2cb26a6e5ccf2450b9e98c9aa7bd5365fae4de61) * radix256 +
         0xfa6a811cee17de6c8018b729533c61dc154727c95afac559cfa653d8811adc92) : ℤ),
    w2 :=
      (((0xa0733c1cb0c5ea5 * radix256 +
           0xe49a2df1da8c2307426aa928bd57c7e93f3d3d4b2ab9bf3e9f9d0d0f3657eb2f) * radix256 +
         0x50470dbd8e6ce242107b9d8147fa6b042951f629c6589d0748511e39554b8ac) : ℤ),
    w3 :=
      (((0xc1fe80f320df1f9 * radix256 +
           0x68e97b28b76a74e548489a51cb4056ab7af085b0a6225c00080aaea732238037) * radix256 +
         0x442e516a6597bdce4053dfd66e87aa83b2dfbdcf269bf15317eb257285f1d9b5) : ℤ),
    w4 :=
      (((0x451a240845b6e6a * radix256 +
           0x1c2c323a33ef1e61e63f37ea411fef36fff9ce84aeaa86c53d880e2ca9654a58) * radix256 +
         0xb899ee7e390dbb911eea7c16bddf89891fb3b904cc8c96d0170ed3bfeb5644ba) : ℤ),
    q :=
      -(((0x286c11a8253d241 * radix256 +
            0xf53881a5455c9d0870d33650eb927b375cd555cc0b3f05d56a354539517f9409) * radix256 +
          0x41d0929eb50a22db612e3b12955cdafcb744d639609384676ef963abe95fa450) : ℤ),
    nUb := (0x75e6946ddc0a34e1d959e75a0bec6f5a986 : ℤ) },
  { k := 442, b := 720, Q := 738, N := 1,
    uLo :=
      0xffffffffff * radix256 +
        0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe,
    uHi :=
      0x10000000000 * radix256 +
        0x3,
    w0 :=
      (((0x6d82148ba51598a8 * radix256 +
           0x7c193889b46bf4ae69334a38bd083bd698a9a2877481cfd682e5dad08e3ab81d) * radix256 +
         0xf69382c1e7805dacfc1f83e8f0ce8a9eb0e012b297f4960687ddaae245c1f7ee) : ℤ),
    w1 :=
      (((0xad90f74858ae0b76 * radix256 +
           0xf6afb024c601d283da9373d8ebeace01728c04c24ef0f4d43db86a35a9a48124) * radix256 +
         0xced58ccc1917e730a1b5d263baf8aea6415ca3806cceab38c1a853a8b7dd1976) : ℤ),
    w2 :=
      (((0xfe451e59f7b0e0ae * radix256 +
           0x7564cf4af3ea1c7a1716c90863eb8a8dba7dd5f7471b123c17550b52aa218e2c) * radix256 +
         0xb89f1833cc67aad7666811abee97d4b451e4b07cfe503dd84169357633ade387) : ℤ),
    w3 :=
      (((0x1336d9cfa1e6aaa35 * radix256 +
           0xcf806572be84ccbafd6bc79ab9b4252b39747b768fbd53dfe8ccc5f3559689a7) * radix256 +
         0xf4e3cfae630f419db5722ca3fdf19877dfd695bf5ee90cbbb7e6d7e25b76889c) : ℤ),
    w4 :=
      (((0x6d82148ba51598a8 * radix256 +
           0x7c193889b46bf4ae69334a38bd083bd698a9a2877481cfd682e5dad08e3ab81d) * radix256 +
         0xf69382c1e7805dacfc1f83e8f0ce8a8af14bf586c18d747aef9a51e2443d74dd) : ℤ),
    q :=
      -(((0x400ee2bcb39872ce * radix256 +
            0x7a96779b1195ddd5716029a02ee2922ad9e2623ada6f24fdbad28f651b69c906) * radix256 +
          0xd8420a0a31978983a5964e7aca2a45f241dd5517b94eb1f165752dc90d5ae5ba) : ℤ),
    nUb := (0x77c8f09814d54fd849765a8d321768ec9d4 : ℤ) },
  { k := 443, b := 715, Q := 733, N := 1,
    uLo :=
      0x3ffffffff * radix256 +
        0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe,
    uHi :=
      0x400000000 * radix256 +
        0x3,
    w0 :=
      -(((0x298e503894534ba * radix256 +
            0x9286169d7b13fbcaedf0c7c28a34caa9ef6e965a467ef5d04afb0700b36c0f91) * radix256 +
          0x81615d1a20b2890b8c588dd9a1ec216d4a0fab8f0de6c57608cbfa348020ae9a) : ℤ),
    w1 :=
      -(((0x41dd53e78acdfc7 * radix256 +
            0x756617ca017a642c524763e1bf600b7a05d2fcb2b3f4b64d6f01302b833cf6f7) * radix256 +
          0x8a8607d4c5abd5f6546b70dc79b47b061da3f7f4f3fd7057bd7e38b0e2ac811f) : ℤ),
    w2 :=
      -(((0x607d660fed835b0 * radix256 +
            0xe4828e678b0f59f36b6e41aaf77c8006cd8c96ccc66bc6501ac7af16501b01c8) * radix256 +
          0x23013fbdefc978263310253902fba36e4bbaef6fa53062e6c3ebdec23095afb4) : ℤ),
    w3 :=
      -(((0x74a985795a465ab * radix256 +
            0x63af8860301ee970c3014e1f31410326b900226fbbd67c34e5cad0e5f266f8fd) * radix256 +
          0xfa11b166908187475e8eda372eb7aea50157377b7f25a03ecbe1b51498587723) : ℤ),
    w4 :=
      -(((0x298e503894534ba * radix256 +
            0x9286169d7b13fbcaedf0c7c28a34caa9ef6e965a467ef5d04afb0700b36c0f91) * radix256 +
          0x81615d1a20b2890b8c588dd9a1ec216d0e1bd406271434319b92e7dd537c66b9) : ℤ),
    q :=
      (((0x184f03aef67ab0c * radix256 +
           0xe2e0012c8666686164569c1f352b40d0166466586d75c07d2406292acfd0e766) * radix256 +
         0x924aabaa4f94ceac812e302d7c85a0006a6a4b88f376400624525e08fff8d28) : ℤ),
    nUb := (0x79b1e470d0e0dcb3bcd7a62d689b22799b2 : ℤ) },
  { k := 444, b := 715, Q := 733, N := 1,
    uLo :=
      0x1ffffffff * radix256 +
        0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe,
    uHi :=
      0x200000000 * radix256 +
        0x3,
    w0 :=
      (((0x3f63c50281b79b5 * radix256 +
           0x336fcd30eb904aef3808fb35e85d6a60009eb6fd9531fd4bf32a35136c8e1cb1) * radix256 +
         0x232ed8be571a08ed1cac3819e4b905e04d7af0865c1d3a0ac525812b6062cbaa) : ℤ),
    w1 :=
      (((0x647867ff36add24 * radix256 +
           0xff4d37d40db72fe565b0a8a6da347e5fab052082a50ea6587e5dad5b8c6c1a67) * radix256 +
         0x611d681c8c96f9abf19926dfe4896a8ef906920e12c4bcb03961e61ffa27bcda) : ℤ),
    w2 :=
      (((0x932fb6cdff7725f * radix256 +
           0x497967e12c38143b25831718a579d0854b0f1ec62b47bc0c4dee94b97b795009) * radix256 +
         0xdc054fc281b799e9f4f3a9e83566081915d4ac3bdf028127bfb1b8427c3056f7) : ℤ),
    w3 :=
      (((0xb1f51bd8acd7336 * radix256 +
           0x1ae1ed5f7a56e80fc31d3bf020818598f54a5a6b8e026bd3d1d7d55c145d1439) * radix256 +
         0xe7bf7466a0eceec06f6fc67126c5e01ebe51ad4856a6554988c2e51cf37a575f) : ℤ),
    w4 :=
      (((0x3f63c50281b79b5 * radix256 +
           0x336fcd30eb904aef3808fb35e85d6a60009eb6fd9531fd4bf32a35136c8e1cb1) * radix256 +
         0x232ed8be571a08ed1cac3819e4b905e01fc114057f0734ce199098e5785cb379) : ℤ),
    q :=
      -(((0x2514a2fcb4f636f * radix256 +
            0xcbdd6aa32226e4f62da7ad70f1d713ffaa6669850fdca90c8b3378481fddfdb6) * radix256 +
          0x3dee8f5e357cf0bed4eceec5ffd064fd8f3463da7a4fe0fc24ce758fe6f35864) : ℤ),
    nUb := (0x7ba183259d8b28dc1bc90845751ab3b5e00 : ℤ) },
  { k := 445, b := 715, Q := 733, N := 1,
    uLo :=
      0xffffffff * radix256 +
        0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe,
    uHi :=
      0x100000000 * radix256 +
        0x3,
    w0 :=
      -(((0x4a2a045a368f02e * radix256 +
            0x3fd8655c0eda2a187f87195a55b052f86d659de7b9302f0b643d5df5bf18d24b) * radix256 +
          0xa4522c8005ce5ac42412d832233e036e37c210cf30d7b247eb7df1f28308b7c0) : ℤ),
    w1 :=
      -(((0x758c1fff0cbaa52 * radix256 +
            0x404e008dd4f968ede19d0f68f127af5e9dcecc7c8cb1ffefb8f8ec86bcb5e9c2) * radix256 +
          0x18859aaa63537f630ccbffc29712af67b3bbd665000c26ec66be072f205bf894) : ℤ),
    w2 :=
      -(((0xac342a91b652bf8 * radix256 +
            0xe55a354c50b0caa2adc1cc54030f48983dee4debfed1fe451bc52396a5951dca) * radix256 +
          0x648d940e2b9ef015f511c13e8712add895d270dc8461dab03e36874c7066c4c0) : ℤ),
    w3 :=
      -(((0xd0347cffe37ed2d * radix256 +
            0xa8ba08bb8f2b85385d12ee287a329c708e03d2ca2a4e9398c543f30a882c96bb) * radix256 +
          0xbe8a1b1b2620986152956a193ed479529cb0f2faacb65a089fefbbb6259ca249) : ℤ),
    w4 :=
      -(((0x4a2a045a368f02e * radix256 +
            0x3fd8655c0eda2a187f87195a55b052f86d659de7b9302f0b643d5df5bf18d24b) * radix256 +
          0xa4522c8005ce5ac42412d832233e036e1d024eb97e136cb4e18e2b7bb4907c7d) : ℤ),
    q :=
      (((0x2b621ba4d62ba24 * radix256 +
           0x759b31c61f3ed56215f60e9b775c6630692e94d381d0e454bb8e90fd9d1776) * radix256 +
         0x74336e2a5d85249ee8b9279073d4ac27bce40b1aed42183aff31ed56f7e464af) : ℤ),
    nUb := (0x7d97e0109009e03d7c22944550775aaeadd : ℤ) },
  { k := 446, b := 720, Q := 738, N := 1,
    uLo :=
      0xfffffffff * radix256 +
        0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe,
    uHi :=
      0x1000000000 * radix256 +
        0x3,
    w0 :=
      -(((0x11f77c5934f6882a * radix256 +
            0x531e7511ceee9829b96f4f7f55573f9a45073cbe55ef0d12d3c3de30c2c80e8) * radix256 +
          0x311e1db6bea1c4f0496fa82fbc60d0fd30ab003aa17943c30bc05c748a08106) : ℤ),
    w1 :=
      -(((0x1c7a032d981a32e0 * radix256 +
            0x8e7926ce2a298059f3c696efb6aaeba025a50918f11cc8de73b68b9cc478cd9d) * radix256 +
          0x8d9322da88e17b0825db9c6053d322075c9f4e79d6af7838d20dbc1f5b27249) : ℤ),
    w2 :=
      -(((0x29b7acd6d1e2fdac * radix256 +
            0x5b7ec3d5e6e08ffd3b80c4d545c6f81087984e003c38b07de3c48b02daa22d3d) * radix256 +
          0x448d8f284ba2042845e454b932bc59ac547075b60608ebfa4f555204acb71c2a) : ℤ),
    w3 :=
      -(((0x3270639049f65b78 * radix256 +
            0xcd003646130d350b8748a4dfc290c6488f52d65fce6937da18cba16476b49997) * radix256 +
          0x279c61f52196b5112f0ac7eb9a1e4254aa1a27571be075980560ef3940c6fc26) : ℤ),
    w4 :=
      -(((0x11f77c5934f6882a * radix256 +
            0x531e7511ceee9829b96f4f7f55573f9a45073cbe55ef0d12d3c3de30c2c80e8) * radix256 +
          0x311e1db6bea1c4f0496fa82fbc60d0f9f33608521d5bcaacb9c9a25e280c1a2) : ℤ),
    q :=
      (((0xa8286d46323aab6 * radix256 +
           0x89473f7d0d3a96d7582fa1f7c15577a68154954d0bbdd80d467a4db9b84c4cb5) * radix256 +
         0x5c750523ca3fb617dc6bf430977256a7ae55f2e1819fb979d2e5e0754c1f83c) : ℤ),
    nUb := (0x7f950eb892c9c942d40be0061982bee9efc : ℤ) },
  { k := 447, b := 720, Q := 738, N := 1,
    uLo :=
      0x7ffffffff * radix256 +
        0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe,
    uHi :=
      0x800000000 * radix256 +
        0x3,
    w0 :=
      -(((0x107127bd7c5fbf4a * radix256 +
            0xa4c1fb8b030d1f96419f4716a8150b68697b6844b7ff7636ce36499b968f22e6) * radix256 +
          0x452d0a093ece9e1389ea11e02c4d0cee4671b43168947965b75d2dd333102975) : ℤ),
    w1 :=
      -(((0x1a0f5a6bcb489286 * radix256 +
            0xe73d8384889df475fdbf5602a7d95928634ad7fdb48d4c12674ec1c83a7f7e19) * radix256 +
          0xda63d4501ba06f103787449d949b1b5f54b21fabdf56f9e104be16047d6d3e43) : ℤ),
    w2 :=
      -(((0x262d5b15736012bf * radix256 +
            0x3762fafec0f4e1700969c610fdd17dea313d7b23d1b0676c08da80833a0621a2) * radix256 +
          0x6a25e3c1e288f8c1ce9ce0faa92b09234b7517446f3c282914f094fd60aa703b) : ℤ),
    w3 :=
      -(((0x2e2897b90470c6fc * radix256 +
            0xaa01dcd6ea384a9b7076f95e95bfe098b649cb3c85e049e832a4064465bf338a) * radix256 +
          0xfe260d5b4bac6fdb1308085bc53b229bdf40900fe38a3960976dcc8da5c773d9) : ℤ),
    w4 :=
      -(((0x107127bd7c5fbf4a * radix256 +
            0xa4c1fb8b030d1f96419f4716a8150b68697b6844b7ff7636ce36499b968f22e6) * radix256 +
          0x452d0a093ece9e1389ea11e02c4d0cee2eb92d2ec5bd2d68c4cde2f55ae1ad25) : ℤ),
    q :=
      (((0x99e32ae4ee8d33c * radix256 +
           0x427b87f98590d4dfbc200eebffc44dbff9cf6fb8fc8dd5db9918782ca3f05b33) * radix256 +
         0x9536ca46dcd1d0fcad9d32bd684e0e9a421aee0ea60f28834a464832cb1bad19) : ℤ),
    nUb := (0x819922d1b327eda63ff56017a4cef23fbef : ℤ) },
  { k := 448, b := 720, Q := 738, N := 1,
    uLo :=
      0x3ffffffff * radix256 +
        0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe,
    uHi :=
      0x400000000 * radix256 +
        0x3,
    w0 :=
      (((0x3741ac7404d68fad * radix256 +
           0x2e176ef4be66b7ee8479945beb2e090be07b18ecf407f6c7f78a48cc6f62ddfc) * radix256 +
         0xf6c59b07e53165785cff0ad69294956c646304cf55bef27b6120edef0eceff7c) : ℤ),
    w1 :=
      (((0x57945cbe1229f2cd * radix256 +
           0x9a2c5cb0cf5dd3356254e0aa1a6b198e4286a2ed778c5504240d55c0ef36d20a) * radix256 +
         0x7a1c2374bca50adb98e4d95e3670950b4ecfdacf8ec5a0a4f05ebc5d0c975c06) : ℤ),
    w2 :=
      (((0x804d3cafd7c195ab * radix256 +
           0xb43ef20925d6a59a5ddd4f0f31c34383260fd47bdce4d41efc1fe7c05089d2ff) * radix256 +
         0x8128376ac963dfb57909c32122b2f650561bde52c5437296c29f8ca18100d363) : ℤ),
    w3 :=
      (((0x9b1fed3154a42f9b * radix256 +
           0xb2b4f8afa7883fb3a5f1287935ba066e6ac1c147a138c16ef58d6dbc34a649e0) * radix256 +
         0x6688c9f3895137db7662da22efdbe378ef9dc0590684921af6448c1e330a0228) : ℤ),
    w4 :=
      (((0x3741ac7404d68fad * radix256 +
           0x2e176ef4be66b7ee8479945beb2e090be07b18ecf407f6c7f78a48cc6f62ddfc) * radix256 +
         0xf6c59b07e53165785cff0ad69294956c3c87127a5d156432fd962d71a8a168c8) : ℤ),
    q :=
      -(((0x2052b04a0d536320 * radix256 +
            0x6c14edbc10f71b46dddb4c4e2f3d1082620b8a0083845e3c2c830cf47fd3f40d) * radix256 +
          0x8356886cd773a5633be5ce87a3dbffe44e53b54272deb62ed9cae8bc347b0d3b) : ℤ),
    nUb := (0x83a4303d6f8463a6549e7bcf2e000000000 : ℤ) }
]

private lemma certs_419_448_ok :
    checkFiveDBatch 419 448 certs_419_448 = true := by
  decide +kernel

/-- For $419 \le k \le 448$, $n \ge k + 1$, $P(L_n^{(k)}) \le 7$, and
$n < 8.5 \cdot 10^{20} k^7 (\log k)^3$, we have $n \le 620$. -/
theorem smallK_419_to_448_le_620 {k n : ℕ} (hk_lo : 419 ≤ k) (hk_hi : k ≤ 448)
    (hn : k + 1 ≤ n) (hp : largestPrimeFactorNat (genLucasNat k n) ≤ 7)
    (hn_ub : (n : ℝ) < 8.5e20 * (k : ℝ) ^ 7 * Real.log k ^ 3) : n ≤ 620 :=
  smallK_range_le_620_of_batch 419 448 certs_419_448
    certs_419_448_ok hk_lo hk_hi hn hp hn_ub

end Papers.arxiv_2311_13047
