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
# Certified 5D LLL Bounds ($n \le 620$) for $179 \le k \le 208$

Verifies 5-dimensional inhomogeneous LLL certificates for $179 \le k \le 208$ using
`checkFiveDBatch` and `smallK_range_le_620_of_batch` from `SmallKBatch.lean`.
-/

public section

namespace Papers.arxiv_2311_13047

private def certs_179_208 : List FiveDCert := [
  { k := 179, b := 670, Q := 688, N := 3,
    uLo :=
      0x2000000000000000000000000000000000000000000166000000000000000000 * radix256 +
        0x1782dffffffffffffffffffffffffffffffffffffe,
    uHi :=
      0x2000000000000000000000000000000000000000000166000000000000000000 * radix256 +
        0x1782e0000000000000000000000000000000000003,
    w0 :=
      (((0x4a1bce * radix256 +
           0xc4b76845f76f439f405b0614904834ac8fd8e08582fdfcc647b85efba8798915) * radix256 +
         0x388389bead54686ebbaad23cfdb65c0efbbbd924a49e5d99bae23b9f69b2bf3d) : ℤ),
    w1 :=
      (((0x75759a * radix256 +
           0x8fe5c9e78ef1d46f5c92b12dbdeb50152541203fa3c05267140f7763af6d4efa) * radix256 +
         0x215aadde369530b8150bed217d64d45597cc67e732566f50be16699bec69ebb8) : ℤ),
    w2 :=
      (((0xac132c * radix256 +
           0x5c5b42921abd78d265d58e5a30eabdf512eb2b2206c4b24db97dac3a9154fc16) * radix256 +
         0xc4b89175f992976dc6a7b54ee7da1f02b4f71e6af5b6da7c179b7b4e82dc725a) : ℤ),
    w3 :=
      (((0xd00c99 * radix256 +
           0x2a2ebc1faec25c8f44d79511b752d4d6f9a4d970963c466f7abe445e62f03cb) * radix256 +
         0x65349439716c5607991f1373f4b2a7253fd40f9fe5cd238b697ab4e5a12adfb9) : ℤ),
    w4 :=
      (((0x4a1bce * radix256 +
           0xc4b76845f76f439f405b0614904834ac8fd8e07ed4557623c094a54ec835134b) * radix256 +
         0x41ed81e0a3a53791e21d883b95051b8fe3124db08abc0480cd834c047e5a808b) : ℤ),
    q :=
      -(((0x2b59cb * radix256 +
            0xcb2e61a1978290d01c37ab192da31b6895684456a90f3f1f6453e5b57632649a) * radix256 +
          0x69b5e75a38272b5ceb29dd9a683563300724d2c9f68812f91c6e3e68d8f56be6) : ℤ),
    nUb := (0x21100250547bcabc87a58f969181c7966 : ℤ) },
  { k := 180, b := 670, Q := 688, N := 3,
    uLo :=
      0x100000000000000000000000000000000000000000005a000000000000000000 * radix256 +
        0x2f8c7fffffffffffffffffffffffffffffffffffe,
    uHi :=
      0x100000000000000000000000000000000000000000005a000000000000000000 * radix256 +
        0x2f8c8000000000000000000000000000000000003,
    w0 :=
      -(((0x401801 * radix256 +
            0xb5bd925a8507ddf6483fd36de8327b24daeada8d2da4b20231a13db3f68b358c) * radix256 +
          0x4da59b13367a4809a19d8e6f8830c1612bf7fa4751522e41cf43ef1ff3086595) : ℤ),
    w1 :=
      -(((0x659613 * radix256 +
            0x46c1c8cd63aaac5c1330231ab19ccd6b94b4766350711824afa34695c2274291) * radix256 +
          0x29a0833df2a91d09b8a371448faae634549003bd83201cc1da369728d7e2ee95) : ℤ),
    w2 :=
      -(((0x94d236 * radix256 +
            0x315071d8b74baa9171bb0ba862aaba8243c2f3f382e6b63fda93ef1eda823ca0) * radix256 +
          0x60db6f80ed688976ab3d7557c04bf040bc59d60b95b19e1c1fe727fe05686a9c) : ℤ),
    w3 :=
      -(((0xb3ef19 * radix256 +
            0x2b02b84bf25c307fe42455eb79f083e5ba997ea9957e7d84cac0d5c546e63408) * radix256 +
          0xe34b95aebc7a148023547df1f8f9434b4ecc519e7f1c6d515aa5f9f1def0b51d) : ℤ),
    w4 :=
      -(((0x401801 * radix256 +
            0xb5bd925a8507ddf6483fd36de8327b24daeada8a49e6b247cdd37c473d0a8ee7) * radix256 +
          0x8161fd1e92259f8ef4a75dbc2223c1d07373ea70399c7586a6f94182bd7fdecc) : ℤ),
    q :=
      (((0x257e11 * radix256 +
           0x91043672dea2ce65caf04facc96a5246b9c99dd786538b286c789b56893a5eb9) * radix256 +
         0x4992dcf372efc2237ba092167c880858053bd65fe3866359ee79d4036bf27ffd) : ℤ),
    nUb := (0x22609a67b0fbbb2374eca60b096b68000 : ℤ) },
  { k := 181, b := 670, Q := 688, N := 3,
    uLo :=
      0x800000000000000000000000000000000000000000016a00000000000000000 * radix256 +
        0x6027fffffffffffffffffffffffffffffffffffe,
    uHi :=
      0x800000000000000000000000000000000000000000016a00000000000000000 * radix256 +
        0x6028000000000000000000000000000000000003,
    w0 :=
      (((0x8f124 * radix256 +
           0xbc9b4beca5687271a0f88cb6ba42fbbbd44932cd7428223d7f9c118a28205dd0) * radix256 +
         0x799f516371adb05e7f92f39b4bfe1ea264db7a733e8420a371fd8820cf364c02) : ℤ),
    w1 :=
      (((0xe2c34 * radix256 +
           0xe4735bd96dd3e5848403fcc0e8f8d7289efc3f9814e970f4c591a45962cffb2d) * radix256 +
         0xf2db832902e6f29c3eabebae77ab150fd13ed6cc4b313532e6f232920895761) : ℤ),
    w2 :=
      (((0x14c33a * radix256 +
           0x3491634f767b5d3aeb9ede94be54179a08196958f4d0f2520b68b3923583f94) * radix256 +
         0x953c6f1417dee560bbb1ea5f0ea149eaeb88db912b7aa2ea984541940a0cde1c) : ℤ),
    w3 :=
      (((0x191a70 * radix256 +
           0x33215dd25d4987c4fc9dbd731c1bf94f0df6c5f6ea5a3fcf94b14b58b3d86728) * radix256 +
         0x5639d32098718789c072562c4ed2ce8cc81a581e4120d77f3a819d3962fb0a0c) : ℤ),
    w4 :=
      (((0x8f124 * radix256 +
           0xbc9b4beca5687271a0f88cb6ba42fbbbd44932cd408dfd65ae3fb3493b3e577c) * radix256 +
         0xad4e9f347a644c79233962dd8a2447a7d090395e8c530d9fa47994cd15560ceb) : ℤ),
    q :=
      -(((0x53b10 * radix256 +
            0x27d80fecc86b7312e30b700a2eb5db6ccab30ceea455b00163c205748dc407d8) * radix256 +
          0x83356cebb463cc33b8635987abd45689086ffe440a0b836e656d379f69f7b9b9) : ℤ),
    nUb := (0x23bc9b249a838fc1b1b299f291e2fdeca : ℤ) },
  { k := 182, b := 670, Q := 688, N := 3,
    uLo :=
      0x400000000000000000000000000000000000000000005b00000000000000000 * radix256 +
        0xc270ffffffffffffffffffffffffffffffffffe,
    uHi :=
      0x400000000000000000000000000000000000000000005b00000000000000000 * radix256 +
        0xc27100000000000000000000000000000000003,
    w0 :=
      (((0x7153bb * radix256 +
           0xdf84af7eec2de9223a75cc70cdd920ccc9a69759e1ce743773be27e598cbbe30) * radix256 +
         0xe48ec8ba29d08c874d64ece600f1a7bba4eb4dbc05c0bc6f3055d291a2ceb37) : ℤ),
    w1 :=
      (((0xb39e82 * radix256 +
           0xa1b0c2c0e6399a4832c6e0e9dba5db58ac622267275888cac8d11badcc9127e0) * radix256 +
         0x86b7bad2566aae700b20b386e4c2068563ba64f6af4d5989335a16d71018baf9) : ℤ),
    w2 :=
      (((0x1072328 * radix256 +
           0xf42e4159be286838aea62e391691d6da3897370bf1d9273c7f23d8aaa45b61f0) * radix256 +
         0x716cae66ee875b73a66f29a109b69dd8f1a021126246a97b8136abee5ff4e20f) : ℤ),
    w3 :=
      (((0x13e263b * radix256 +
           0xe11c68df00942d3a2538488bcee5bce5f93834eefec8b0e6a4597b749bdafbfa) * radix256 +
         0xef20e0f4249699189419d565009fc89b63893f2fab17803e99af40a2b5414337) : ℤ),
    w4 :=
      (((0x7153bb * radix256 +
           0xdf84af7eec2de9223a75cc70cdd920ccc9a697589ad048e75ea3fce362640120) * radix256 +
         0x96888efb8087895c3026dd5b9946d978640c3bdaf924eae81388acfd58e8f988) : ℤ),
    q :=
      -(((0x424ac6 * radix256 +
            0xc22c1341fa0bb125f85114790dccba8be2bb8bf2c341251ccf1b23006293c436) * radix256 +
          0x2e70786e9f8ebdf920bc8419301dbed5012754aba21b29c4faa4451b818863a5) : ℤ),
    nUb := (0x2707b9010d9c6627cc4b23da247cc2264 : ℤ) },
  { k := 183, b := 670, Q := 688, N := 3,
    uLo :=
      0x2000000000000000000000000000000000000000000016e0000000000000000 * radix256 +
        0x18929fffffffffffffffffffffffffffffffffe,
    uHi :=
      0x2000000000000000000000000000000000000000000016e0000000000000000 * radix256 +
        0x1892a0000000000000000000000000000000003,
    w0 :=
      (((0x4e9767 * radix256 +
           0xb0b6a28440783c47934302e5c74058d8eb8f937dc3bc9411e3181f7252c715c6) * radix256 +
         0x74353f00f95d3ada8dd0aac9288d06c07dd3e38511707b51a400e31badff5046) : ℤ),
    w1 :=
      (((0x7c9080 * radix256 +
           0xa583066ce023d32a731290cfaef506f1a8218c5a9324c189b826eeac7860b11d) * radix256 +
         0x8b5035102e3edc4e0e80ceb5dd3fbccbda071d9bb911e04a6cf2e0c8a437345a) : ℤ),
    w2 :=
      (((0xb67bcf * radix256 +
           0xd31f46ed1a91796e2ef4e6348e09afbbde786a700cd935a590fdf84ea6579ff6) * radix256 +
         0x87be3b05fd023a9dba65c85eaf89d4a68a98cc3bccc750a9a939884f0e9e3e01) : ℤ),
    w3 :=
      (((0xdca24f * radix256 +
           0x8e850954bda9bc2637981a75674acfca9be7d03bec184897e009ce83b6222d91) * radix256 +
         0xcb4986c68c3358aaf70dea2dc6ddbdc6d9869809c6321407d33bbe1857a02234) : ℤ),
    w4 :=
      (((0x4e9767 * radix256 +
           0xb0b6a28440783c47934302e5c74058d8eb8f937d525a699af705c129c9adf9d5) * radix256 +
         0xb0c913d6e00e87cad759ce1778c68dc6d73e54d2c3c0f4f4e462164c591962b1) : ℤ),
    q :=
      -(((0x2df918 * radix256 +
            0xf4cc63e89fab96e2dfcf8de9e7b4ae18bc91f92cd404d00fc4b003c03bfca896) * radix256 +
          0x56c6c1c51116aa8a4605042ec8619ebb4858272a1f72e9227fc4a790ff7dd80b) : ℤ),
    nUb := (0x288e699fb4bf9e6202dbfc2797ae2512d : ℤ) },
  { k := 184, b := 670, Q := 688, N := 3,
    uLo :=
      0x1000000000000000000000000000000000000000000005c0000000000000000 * radix256 +
        0x31aefffffffffffffffffffffffffffffffffe,
    uHi :=
      0x1000000000000000000000000000000000000000000005c0000000000000000 * radix256 +
        0x31af0000000000000000000000000000000003,
    w0 :=
      (((0x5d8fbc * radix256 +
           0x365a289f9755d879e0e8fbdbb65fc94b4c401a160cb55e02eb831e58098f8900) * radix256 +
         0x6d4baf53d1cf9c87ea6751c57781a3c21d6fdabf4a91dbdf48a39f538e519403) : ℤ),
    w1 :=
      (((0x944a9a * radix256 +
           0x24ef8ea576126a65b95bd6f4e17e823ea8c072de2fdb064309a5c16855d7a401) * radix256 +
         0x71045588075968f1ac690a6ca0e2abb2cee3b8ab41c42d68e39089ae515d4a63) : ℤ),
    w2 :=
      (((0xd93e34 * radix256 +
           0xf6e476063ef87a7bd38364a2766f19e0c94867e17df3f370edd782d26c329134) * radix256 +
         0x9cf40fd62c56b4bf2ba1d01be31f0de359258fbff56212e083b74e626048d323) : ℤ),
    w3 :=
      (((0x106a905 * radix256 +
           0x8f4b59e64cdd5a5817a20787e983fae6d2cc06cf1b09ed496fdf1fc2f59ba122) * radix256 +
         0x334649867940ad63c32cac984530b74633e1f0e2b4ced3bb8eb552ad67ff5044) : ℤ),
    w4 :=
      (((0x5d8fbc * radix256 +
           0x365a289f9755d879e0e8fbdbb65fc94b4c401a15c937d7a9a08ff9a4acb6fac8) * radix256 +
         0x287771598a9914301a3e0240634f629d571b132b5504b0c211998c8c0c0b6f0a) : ℤ),
    q :=
      -(((0x36badd * radix256 +
            0xee956605debc91ebd872db192b1eb8f35c8058f807e3fef2f8adae58849fb244) * radix256 +
          0x8655f6cf693c8d6524b094c9f7ef71bdce5eceb5b3f46405e1a49aedb1d66565) : ℤ),
    nUb := (0x2a221fcb288a206e9f78d46d756750000 : ℤ) },
  { k := 185, b := 670, Q := 688, N := 3,
    uLo :=
      0x80000000000000000000000000000000000000000000172000000000000000 * radix256 +
        0x6472ffffffffffffffffffffffffffffffffe,
    uHi :=
      0x80000000000000000000000000000000000000000000172000000000000000 * radix256 +
        0x6473000000000000000000000000000000003,
    w0 :=
      (((0xb43bb * radix256 +
           0xa1ce42fb881b2d410bbbf47ded59e7281330f8159f3134a6268ed13cfc75ca68) * radix256 +
         0x8cc4717fc7c1c15314ab475718a3dad68540f7b3de6a18c4ec1e228a973acb20) : ℤ),
    w1 :=
      (((0x11da9b * radix256 +
           0xcb22e2b9b2f01595c3887eb07e8884e367452e80a94db69cf807aaebf0ce3685) * radix256 +
         0x3e01144d18eabae27f88b2d7e16aa136c41b7e7528631a47cfd21c35f509a82b) : ℤ),
    w2 :=
      (((0x1a27d2 * radix256 +
           0xe019c493f8bb021a15f4902dd980266ab0d5793e5aa87c6522557fc91c11149) * radix256 +
         0xbccc2cdb9d7265eb9a4fac002fc99c935e1c5d07dcd769660aded539a984d272) : ℤ),
    w3 :=
      (((0x1f9fa9 * radix256 +
           0x6f6ec325830a855262d060d9866fe62a8645d40df654b969ad8499aeb420e1ea) * radix256 +
         0x89c6e6fcb1761ba5e91e7a3e36456b9ad0463213155823cff1d19603be5bce9b) : ℤ),
    w4 :=
      (((0xb43bb * radix256 +
           0xa1ce42fb881b2d410bbbf47ded59e7281330f8159b211e6d7ca2e452eff05f64) * radix256 +
         0xa6b8518ae5e8bbcbec6d7f5f9914c1ace8c22d6cc02d0a2c158017452c2038eb) : ℤ),
    q :=
      -(((0x696e0 * radix256 +
            0x29549fbe2ad4e854b7cc8a32912e9dbb5414366df041b26565d090afe38b72e4) * radix256 +
          0xd738c58922ae40aacc485f072e6fb666c23a58dd07bbc0fe4995ad597c5cd98d) : ℤ),
    nUb := (0x2bc33797cb34cea8095ceab199f6a1c85 : ℤ) },
  { k := 186, b := 670, Q := 688, N := 3,
    uLo :=
      0x4000000000000000000000000000000000000000000005d000000000000000 * radix256 +
        0xcb12fffffffffffffffffffffffffffffffe,
    uHi :=
      0x4000000000000000000000000000000000000000000005d000000000000000 * radix256 +
        0xcb1300000000000000000000000000000003,
    w0 :=
      (((0xb9bb7 * radix256 +
           0xe1696db1ad1cdae2798c6a34f8d7863aadda3eac7eb96fb5dce457b61076d6f2) * radix256 +
         0x560bf639bcd270742c8ba126aacee9f8989ef54708e5c0cddfbf5db99b9f5c11) : ℤ),
    w1 :=
      (((0x12660f * radix256 +
           0xe1f69dd9ddd1b1a6dd93c19543cc76b6eda9feced83eb6a6d6a313aaa60c0a4f) * radix256 +
         0x2dc7eec1b22ab1575e06bf956195d7b4cc7d6206c237492ee6fa2f2f843147c1) : ℤ),
    w2 :=
      (((0x1af41d * radix256 +
           0xbd72a9448e9189a7e02b46c5554909f816765c8dc9c5e1519b9fada88a07f034) * radix256 +
         0xf0e3db1634a09d9baa8636d11ae8a494ed6c10df58fe511b6c9f521c68769fd0) : ℤ),
    w3 :=
      (((0x2096aa * radix256 +
           0xfebcc0940d32a54bb21b8670cd3b8438dc39d70c48db7047d84f5544f9e7418d) * radix256 +
         0x27d18a2d399fef3ca19890e1d465b5260f13b7dabb4a51f36e171eabea536c01) : ℤ),
    w4 :=
      (((0xb9bb7 * radix256 +
           0xe1696db1ad1cdae2798c6a34f8d7863aadda3eac7ca186a5a427047a29ae8fbb) * radix256 +
         0x91b4d8e3309fcf53effbf4753c32569c17d426ebbde03d7601ef5b9fbb1838db) : ℤ),
    q :=
      -(((0x6ca58 * radix256 +
            0x8d302830b4d6c4640757604af4f07c3fcfc023da02279459937343d345a052) * radix256 +
          0x5f915a4a8b008503f9e4c0d6e021e4702ef40c90cc11da1ea4daeecb018cbd70) : ℤ),
    nUb := (0x2d720f200a16a79ec9a49ce0467d5affc : ℤ) },
  { k := 187, b := 670, Q := 688, N := 3,
    uLo :=
      0x20000000000000000000000000000000000000000000017600000000000000 * radix256 +
        0x19a85ffffffffffffffffffffffffffffffe,
    uHi :=
      0x20000000000000000000000000000000000000000000017600000000000000 * radix256 +
        0x19a860000000000000000000000000000003,
    w0 :=
      (((0x732707 * radix256 +
           0x5817545f5a09120e8fe6fe1a5b93bd1c9d019f79aa603eff539446b0803af54c) * radix256 +
         0x86913ca500cd7f5bd8cc520fe40ac91428bfe79e33bc6a1c2c47d98c22bdbdb3) : ℤ),
    w1 :=
      (((0xb68327 * radix256 +
           0xafeab152f19bf65bf7070f0cb405b26b876789bf36cd87b7c22a2337a47f9446) * radix256 +
         0x8fbeed612edae88c6a0b2825c38c80ec4845cbd88ade305f2e5822bea1d31c73) : ℤ),
    w2 :=
      (((0x10b602f * radix256 +
           0x56f2779892218ef39639b3b1864202440e0243320371e2699b78d2fe451d4012) * radix256 +
         0xc675666f08382c4f894a1110af6e33e93e44f27727c6e71dbb302d0708a8cbcf) : ℤ),
    w3 :=
      (((0x1434618 * radix256 +
           0xa619bb0cec62c1b26b28d5b2c9f3eb23757cb20f75e5f6e2bbc15036910a5c97) * radix256 +
         0xaf2a06e32b8e5020152240d1272110b1bf969591fd67e0230b485880607dab94) : ℤ),
    w4 :=
      (((0x732707 * radix256 +
           0x5817545f5a09120e8fe6fe1a5b93bd1c9d019f799ffe2b057a3ff9a12df4c456) * radix256 +
         0x9689119079326b482682d22a30d513679aa3bf4e9e85889bf2e6c34f88df2306) : ℤ),
    q :=
      -(((0x435c20 * radix256 +
            0x57d35cf39792e44d672010f25871f54eea65ea4d09d7b19ddebac83f283bf062) * radix256 +
          0x84676ee0aa95e4bb2cee9a562c2e034de17c8407f21ccf3156e8755a234b1b42) : ℤ),
    nUb := (0x2f2f068cdba445f073e188535d021971c : ℤ) },
  { k := 188, b := 670, Q := 688, N := 3,
    uLo :=
      0x10000000000000000000000000000000000000000000005e00000000000000 * radix256 +
        0x33dd7fffffffffffffffffffffffffffffe,
    uHi :=
      0x10000000000000000000000000000000000000000000005e00000000000000 * radix256 +
        0x33dd8000000000000000000000000000003,
    w0 :=
      -(((0x133e69 * radix256 +
            0x47aa10b8277369e23762e4982d53212684697e406e6bf9e637a8192a2622e739) * radix256 +
          0x58a431ce4c9f7554dfd935cdedda3574c981044d9c97eaa1724213d790694b6) : ℤ),
    w1 :=
      -(((0x1e802d * radix256 +
            0x56085109b24690a85d41e1273d21621cfb980abb168828e130e7416ffb3413aa) * radix256 +
          0x9f118e9605aca245ba3a75a11cb4bbe7e5879e206f57347d70d7ac393bf4b5c5) : ℤ),
    w2 :=
      -(((0x2caec5 * radix256 +
            0xceddedd249fe6268de62cb8ac40f926f3162608db9c3aec05126842eea875fab) * radix256 +
          0xb550bceab39b1d2faf63a5aefc6e36f9b42b3319944b76369135766daec2344) : ℤ),
    w3 :=
      -(((0x36062f * radix256 +
            0x53a586e99bf25c1260189fd72a1f6a1cac98cc23b88a30db1d042b09ec6a831c) * radix256 +
          0x793f7944fdf89c1ddb4dd7ab529f24c7c39e6f46553ec1bc2fc6b5ff05db070c) : ℤ),
    w4 :=
      -(((0x133e69 * radix256 +
            0x47aa10b8277369e23762e4982d53212684697e406d8ddf6d3908003f5cfbe331) * radix256 +
          0x181bac4ba752ce9c2feb30d91cd0e06e16a48b5a613576d35c8c697d650be198) : ℤ),
    q :=
      (((0xb41c4 * radix256 +
           0xe5e40518ad326c625defc8f0fce40f6772e8c7b49316210fa068fe30db26e31) * radix256 +
         0x7766ad3a0a4e893290e7ac5f9efb6390f0b2202b18ec4b7d1ac54973df7f38fc) : ℤ),
    nUb := (0x30fa801e5510a4922a70f5ab4393e5a00 : ℤ) },
  { k := 189, b := 670, Q := 688, N := 3,
    uLo :=
      0x80000000000000000000000000000000000000000000017a0000000000000 * radix256 +
        0x68d5fffffffffffffffffffffffffffffe,
    uHi :=
      0x80000000000000000000000000000000000000000000017a0000000000000 * radix256 +
        0x68d6000000000000000000000000000003,
    w0 :=
      (((0x3767e6 * radix256 +
           0x1fe6237059cfe1c6b3396cc1536a51b3bc3067d55a2c21d200b993e543e4773e) * radix256 +
         0x1c0d689f0bb9ba6b05ed16c85573e2ba9c8a5974fec911c88443e7695dd27504) : ℤ),
    w1 :=
      (((0x57d0f2 * radix256 +
           0xaa290572a22c5e71f1aebcc9b568dd6f691532e99ecf6353652a66bba22359b6) * radix256 +
         0x91b758ae09e3173719a0778a58be250e4b4acd70b32ddacb99d4ec8d13d20a56) : ℤ),
    w2 :=
      (((0x80a5fe * radix256 +
           0x4fefc1db419b8ba593c190d153da3dd44f098ecf36c4041c2c1a123a44e736b5) * radix256 +
         0x22e31f9e4a4deeff175f77c593048fc37749ecf85d6d7e76ea24f3e15b0b76f9) : ℤ),
    w3 :=
      (((0x9b8b3d * radix256 +
           0xba502d312c342d65686f7f8a15b1c25b6a834cd93248f823c8e3acdb10eee71) * radix256 +
         0x83ca6fe470966c230dab20fcd0e6c5b6be62a307d074e661e2e8d00c9e5bbc10) : ℤ),
    w4 :=
      (((0x3767e6 * radix256 +
           0x1fe6237059cfe1c6b3396cc1536a51b3bc3067d558ec65a86397f3b0b0fbe76a) * radix256 +
         0xfbe28aa478b59f2b6ab7421a1b50897dc8a99c1ca93854fbc03c3efd30236488) : ℤ),
    q :=
      -(((0x20690c * radix256 +
            0x8a42e202485c7cab3e75500861fe8bbbace4cb152dc71fd94cf5a3d6d27d1715) * radix256 +
          0x3f9676c4dbd29082959e76801b9dedd6c6433d4437c22ab571022910e210714a) : ℤ),
    nUb := (0x32d4e03457afda6f8ad6a78704d7db5a7 : ℤ) },
  { k := 190, b := 670, Q := 688, N := 3,
    uLo :=
      0x40000000000000000000000000000000000000000000005f0000000000000 * radix256 +
        0xd3e4ffffffffffffffffffffffffffffe,
    uHi :=
      0x40000000000000000000000000000000000000000000005f0000000000000 * radix256 +
        0xd3e500000000000000000000000000003,
    w0 :=
      -(((0x567d74 * radix256 +
            0xef34ced8b2713a2f305ffd11d72298d2187f6aa1b04b8f32633f81cd4b94fa17) * radix256 +
          0x6811b30c85d5d764b8e6d369354c309cc68ef911b14e21f36a7593e72c043bf8) : ℤ),
    w1 :=
      -(((0x891560 * radix256 +
            0xf276d7a8ecf66b36e2c26e3af4ac9ea5db9e73f70eb0d76888e680e06b6d3537) * radix256 +
          0x7d6f3fb90fa7e369abe2c233e1dd3904a13174cbdb36ecb2a218908b1dfb58ae) : ℤ),
    w2 :=
      -(((0xc8d2de * radix256 +
            0xdc352a057d7eeabe9870727d3866e9cc0280b9a01e365e0ea8c6c8cb11f41abf) * radix256 +
          0x8b9ac67517fda3ecb04f7be2c699a56956ef4941441cd828059a97a838ed7de9) : ℤ),
    w3 :=
      -(((0xf2ceed * radix256 +
            0x7b0c5834c9e311fdead11c6a61caa3678785bb2a51566312c2e418455f460035) * radix256 +
          0x3da7959378bd35b1b756928d9648b91ab7db89faf39d25461d450628d846b55f) : ℤ),
    w4 :=
      -(((0x567d74 * radix256 +
            0xef34ced8b2713a2f305ffd11d72298d2187f6aa1af520075015faab86c60bf7b) * radix256 +
          0x8cc15ad2f6384264a1f4752475b8cfef9db1e67b3a51bc31e2c269945f200a68) : ℤ),
    q :=
      (((0x3297ec * radix256 +
           0x34208d03a853107b26271291d8a05d3c31f09561556ebb59013aab56a77320b) * radix256 +
         0xdb438eded1ac466b1aa85fbaa0a004d938c335b1ba1315970d5b2d2d66abfc6c) : ℤ),
    nUb := (0x34be8d57563c803ece5e22a9445b76874 : ℤ) },
  { k := 191, b := 670, Q := 688, N := 3,
    uLo :=
      0x200000000000000000000000000000000000000000000017e000000000000 * radix256 +
        0x1ac41fffffffffffffffffffffffffffe,
    uHi :=
      0x200000000000000000000000000000000000000000000017e000000000000 * radix256 +
        0x1ac420000000000000000000000000003,
    w0 :=
      -(((0x83552 * radix256 +
            0x8b08a0f8372084b24dead2ae76666825b3a88ab6ce4245f4d72305e141adf3b1) * radix256 +
          0x29652c9d1b5b63dea81749178f36e6ec4cea2bdcea8cff012c6f12b474d16816) : ℤ),
    w1 :=
      -(((0xd0284 * radix256 +
            0x6b2341ca19334d7d7903e443e60de129aca9d2cd2f72778ad4c706e174362559) * radix256 +
          0x39e0254c105c25d34606c7e745f74d316e8c5881fe04fd1a3e7dd379868b7bea) : ℤ),
    w2 :=
      -(((0x130f1e * radix256 +
            0x9dd610c1286f2c703a84c56da7d9a7134d12014cfaddb4a4ee474494e3ca95c0) * radix256 +
          0x259bd5338bd8065dd2c4c7974cee1f6340d5f5a7c0b3a7ee2cdd1a98d6565205) : ℤ),
    w3 :=
      -(((0x170b28 * radix256 +
            0x6aaf4e2696b2088525f3a191ded90fbe51c48ca5f7ad4c1a33285e65b903de4b) * radix256 +
          0x8985098fedfe4248d36dde57266cf1e2af50e9e69781fe41a8c295c930852095) : ℤ),
    w4 :=
      -(((0x83552 * radix256 +
            0x8b08a0f8372084b24dead2ae76666825b3a88ab6ce366e63926aeea3cd07f270) * radix256 +
          0x3bbcf5f6ba5738eb42ee0c5830344f82abdd81ec60b4fd8bdbe974ff182eb30c) : ℤ),
    q :=
      (((0x4cd31 * radix256 +
           0xe01aa0d1e212c8cb2b1911956fa77903f901481669ea654ff7fa76f57f8a7381) * radix256 +
         0xe11de9f7ca1313ffd6539931b6caddb80e08c37ef1146867e97621a3e3cd6ba9) : ℤ),
    nUb := (0x36b7f0413220736aeb4486179d058d330 : ℤ) },
  { k := 192, b := 670, Q := 688, N := 3,
    uLo :=
      0x1000000000000000000000000000000000000000000000060000000000000 * radix256 +
        0x3617fffffffffffffffffffffffffffe,
    uHi :=
      0x1000000000000000000000000000000000000000000000060000000000000 * radix256 +
        0x36180000000000000000000000000003,
    w0 :=
      (((0x7868f0 * radix256 +
           0x655786558932af3c32e66251ac1e7227f91810ed3493c96f470650a16658e4c0) * radix256 +
         0x6a4f9ad4efbeed0cdd2b0ac3e54b56d0ae0d487b720884007810dee392143faf) : ℤ),
    w1 :=
      (((0xbed85f * radix256 +
           0x5a8db4c6bd126fa3dbbdd7f4d76de0e571ad5006eeacd48a894666155c96c705) * radix256 +
         0x5fd4f17ba36c64b8972a6def2e46f1ed2d5bed4e768f121610801bf1727ebeee) : ℤ),
    w2 :=
      (((0x117954a * radix256 +
           0xc02ddcefb440bee3abe37e32664a4f63ad8f73b00cf967a5bee49993da192ae8) * radix256 +
         0x39cd5db70164d2d6b1a875d1a45dd87a08ade91c0f0bb31365f1ae6b9b63cfd4) : ℤ),
    w3 :=
      (((0x152088b * radix256 +
           0x5ac71d3f53ba5ab49f491b582e801922b1b96c34ff1cc5f74e7f9d8823d4617a) * radix256 +
         0x65c34d145e95c3dfff3f02c25c40a5aa8817a0d037e9b33f8fcfb4ae9ee010b5) : ℤ),
    w4 :=
      (((0x7868f0 * radix256 +
           0x655786558932af3c32e66251ac1e7227f91810ed343cedf0fae895204340ed39) * radix256 +
         0xa040cba52d4a58282d05569b247e76c7dd69452abfa18c2a612ca6ec71ed3e9d) : ℤ),
    q :=
      -(((0x466f6e * radix256 +
            0xf5362e7133dfc067a8d775a32b4f6ebd78953f19fa72ff02fc475620f654f077) * radix256 +
          0x53d381b3c562726f909932be67b76d00cab1949e3a00abad4381a90debf19121) : ℤ),
    nUb := (0x38c173e630e1a8f482ad09c2000000000 : ℤ) },
  { k := 193, b := 670, Q := 688, N := 3,
    uLo :=
      0x800000000000000000000000000000000000000000000018200000000000 * radix256 +
        0x6d50ffffffffffffffffffffffffffe,
    uHi :=
      0x800000000000000000000000000000000000000000000018200000000000 * radix256 +
        0x6d51000000000000000000000000003,
    w0 :=
      (((0x66aaeb * radix256 +
           0x4c5be253093c1ec978ebf8a95744521cd18838c2fbcbd6a6651b814f93220541) * radix256 +
         0x9e53361175ff6f71412aa8a86d4ba410cd94d9b9132c8a9ac5e06a2ace5ae253) : ℤ),
    w1 :=
      (((0xa2b970 * radix256 +
           0xf4e395ba6a0b359c1dade661182f8c23e8bea465c90907c4466336ca72048d0b) * radix256 +
         0xd6135b9e7c36c9bd934a5d2071a5904b851a319bc9e55a2fa6e9b1d9f8ea6e64) : ℤ),
    w2 :=
      (((0xee630c * radix256 +
           0x60d6bb0b2583c6299d9a65c1272054250b3fafec2bef70aeb1be28a3ed4e02a0) * radix256 +
         0xda6f32ccbad688deac6dfebd0669c18592a01059ee85c9ff87632b4ad7648c50) : ℤ),
    w3 :=
      (((0x120397b * radix256 +
           0x7e57a41580c3333e411b8c326d77de565ce3978199d803a7c894ee9df6a35c2d) * radix256 +
         0x2b6c6fce1e1095b839fc485ed16e9a8e1a40bb6d6e4e27653062697dad128294) : ℤ),
    w4 :=
      (((0x66aaeb * radix256 +
           0x4c5be253093c1ec978ebf8a95744521cd18838c2fba6cf17388cdcd0273fc9ca) * radix256 +
         0xcc1ccccbf51fd3a28b1c3679992032400d3532f206009e70b3f4a663916245c0) : ℤ),
    q :=
      -(((0x3c0e85 * radix256 +
            0xa887b36760cf16d2a4c1edb7c0eb3a0717366ba2e8d17d15bb84e461e3617c49) * radix256 +
          0x72f137fbacc210413f8cbf5b59a57e76d314db885c5c8c413d6fad47cb856d9c) : ℤ),
    nUb := (0x3adb857e09d3c32a67a23a3faa742a0cd : ℤ) },
  { k := 194, b := 670, Q := 688, N := 3,
    uLo :=
      0x400000000000000000000000000000000000000000000006100000000000 * radix256 +
        0xdce6fffffffffffffffffffffffffe,
    uHi :=
      0x400000000000000000000000000000000000000000000006100000000000 * radix256 +
        0xdce700000000000000000000000003,
    w0 :=
      (((0x216840 * radix256 +
           0x1c9f383ade1039b8f1896c92e72ee545ac61944270ea68bd7ea78d7490f6f7a8) * radix256 +
         0x62659899a4bd4ef9be1b23b3e0181743dc2197d44d32ff331a1b2b43abf97945) : ℤ),
    w1 :=
      (((0x34f2ff * radix256 +
           0x984f1c38d1631e4560fe18af2324046876cd06b232b43c326c4bf3e0ad29239) * radix256 +
         0xec967fdaa65c6ae99085c9e6940ae963177b2985191fc41ec1979e5ecb9e650c) : ℤ),
    w2 :=
      (((0x4d91b5 * radix256 +
           0xe77e82416770632e85cc595a5f39e12d656a1e6d3d4f2fedcec33b98478c7400) * radix256 +
         0xa27bcef5ef5252ee265e85d22619b2c1eb6a645ada19a7bfa3677bf6e266a0f8) : ℤ),
    w3 :=
      (((0x5dc933 * radix256 +
           0xcdbfeb3bb340168fa3b0f619382de84f18a8167720bda5ce0b67f624d09315be) * radix256 +
         0x94ab03545b696804d1de555dc92fdef4b3fa328e275ad103d213045ff1a9a249) : ℤ),
    w4 :=
      (((0x216840 * radix256 +
           0x1c9f383ade1039b8f1896c92e72ee545ac61944270e462743cc3118e20dad09d) * radix256 +
         0xb1de006ae7ac6de00c5e444c350d2c2f8dc20846ce011c8bf1e2d38ffba0d0c3) : ℤ),
    q :=
      -(((0x138abe * radix256 +
            0xece5b988af05f82b648674f80b035b00db0b3c28b6c38fdea82df550beef803d) * radix256 +
          0xa60823f39ecf981e4d33ed0a56d8b8aaa55a0c78044e9ae2c23c6f272210cd8) : ℤ),
    nUb := (0x3d06948d0c2f1d1a8b66082f48741968c : ℤ) },
  { k := 195, b := 675, Q := 693, N := 3,
    uLo :=
      0x4000000000000000000000000000000000000000000000030c00000000000 * radix256 +
        0x37cbbfffffffffffffffffffffffffe,
    uHi :=
      0x4000000000000000000000000000000000000000000000030c00000000000 * radix256 +
        0x37cbc00000000000000000000000003,
    w0 :=
      (((0xf18491 * radix256 +
           0xdc5198d82e68edc69d7b82c64463277e58da85467744bff1f0fd89b926e416e1) * radix256 +
         0xf89fa79a590c2e45545bad3f40a03e0f4d0926bf3d4d1cc92dbb1d3b5b379176) : ℤ),
    w1 :=
      (((0x17ecbf6 * radix256 +
           0xed1d403ac3b337dc02dc4e6f6c29853d02f41c3fbf2654938d3e546458b0eb5f) * radix256 +
         0x6e491cca0bea51ffd739f119fc5b1d311b0b5b784eacade72449c6561cada1bb) : ℤ),
    w2 :=
      (((0x230c97e * radix256 +
           0x4315b2668a69ddc5627727e28ce14b330725b41769dc2768d3ad4d9886d56108) * radix256 +
         0xae3eebda2ff37e5a9c93d305c4dfcf8eb131edd960bc8ebd4a4a351462f9543f) : ℤ),
    w3 :=
      (((0x2a606bd * radix256 +
           0x5a7ef8f2cbc0b2ff2e3215db246fec5f2791c756435b1bef9befa36034d41007) * radix256 +
         0x245b5e8bef7ca1c1def8a7034147c5bf01322c40999d61f005641423522034a8) : ℤ),
    w4 :=
      (((0xf18491 * radix256 +
           0xdc5198d82e68edc69d7b82c64463277e58da8546772ef8f59b0453cc19a75723) * radix256 +
         0xa296cf9b9c228ee31c7d574d1d08698c839b77adb7ea9de0711f87ac133bd538) : ℤ),
    q :=
      -(((0x8d4765 * radix256 +
            0x10cba762954a4a156560cba927c65dbeaa1996f95845568a507a0b13282fcdbc) * radix256 +
          0xe0515991e006c2508edd9d6c95980f39bc9056bf501ff7b759b346708af5c311) : ℤ),
    nUb := (0x3f4312ed5dadfe9c1b52c1c7db6a992f6 : ℤ) },
  { k := 196, b := 675, Q := 693, N := 3,
    uLo :=
      0x200000000000000000000000000000000000000000000000c400000000000 * radix256 +
        0x70bcfffffffffffffffffffffffffe,
    uHi :=
      0x200000000000000000000000000000000000000000000000c400000000000 * radix256 +
        0x70bd00000000000000000000000003,
    w0 :=
      -(((0x1e1421 * radix256 +
            0x1bcd0598c8ba3c6e1c14d21caca067e9babdda209d34a6f9930077284647dc9a) * radix256 +
          0x3a434199ef44e7da37de89340c964da087b7109bfa33610055fb37710051ded6) : ℤ),
    w1 :=
      -(((0x2fac6a * radix256 +
            0x8eaba2c224aaf6a9aad14b8107ec73d5af3bd56fe0ded00a87a4626b71153ad9) * radix256 +
          0x19dd93ee195af245ad639afd8526e24a8aad5e8e53c7ce07e7b3b61fb5315092) : ℤ),
    w2 :=
      -(((0x45d725 * radix256 +
            0x8953129fa480ceabfdea5ec3075d06349457d9660bd490d2eb9c25d3063c8fd0) * radix256 +
          0x2b5f54ec1bfbaf3b57f8120f746ed647c488a472ac54feb58db87a7dfb25f90d) : ℤ),
    w3 :=
      -(((0x5470fe * radix256 +
            0xf84e308dc10d75b199bcdca6d812c46d7a22ab483f2e4d39c1187343769a780c) * radix256 +
          0x71bc81ed5e49ce72d43a6c380ff929dbb5c2d1c81e3d84a28544a8d82e8d2685) : ℤ),
    w4 :=
      -(((0x1e1421 * radix256 +
            0x1bcd0598c8ba3c6e1c14d21caca067e9babdda209d334bd21128ff3972abd383) * radix256 +
          0x43fb8c3fcbcf51cf5d5bcb7ef28323143f74d9fedaee9178b0cbc1bf5d51ff3d) : ℤ),
    q :=
      (((0x119849 * radix256 +
           0x72de9d295bf0ba3b8ebc79645b4c0bebf47dfb4f44b0c94983fa50efeb2d93f3) * radix256 +
         0x2fd9d984fd5fe1f6c3c295cae04284bd764f557af4c614abb7165ee899796250) : ℤ),
    nUb := (0x419174d851d0abd39c8f0d27fa6c16600 : ℤ) },
  { k := 197, b := 675, Q := 693, N := 3,
    uLo :=
      0x1000000000000000000000000000000000000000000000003140000000000 * radix256 +
        0xe3c7ffffffffffffffffffffffffe,
    uHi :=
      0x1000000000000000000000000000000000000000000000003140000000000 * radix256 +
        0xe3c80000000000000000000000003,
    w0 :=
      (((0x305c716 * radix256 +
           0xbd0f5a95289354eb8e3fd9dd5fad2c3718efeb7480068b8e23e093db2cdbfc54) * radix256 +
         0xaedf1cad407ee30d0315895464ece3b6945b734aba4d421bf9106a05405d551f) : ℤ),
    w1 :=
      (((0x4ca689b * radix256 +
           0x8fa1ebb73785508a1f5ab439339da736ee4f3051196e262698691d72d03c5257) * radix256 +
         0xcd219974d14be5d31974be9a65fb8e8c399e72487a5450e8bd7da02ad1ac8bc1) : ℤ),
    w2 :=
      (((0x704a7fa * radix256 +
           0xdaa2e42876ceeee3fa5ba7613fa78007f52383757e9b443e353673e7fa3021f) * radix256 +
         0x989385c75cf777d32c1618a7b2eb00409a90513668a419ee177da1492d6f19e5) : ℤ),
    w3 :=
      (((0x87c44c3 * radix256 +
           0x887d65870b00daf9403adeb11a920d081e9fb51d16bb6cec21c793299ac72012) * radix256 +
         0xded57e181b7c3f3d8f989c526bebea527f2357d459415169d921174dc074cb54) : ℤ),
    w4 :=
      (((0x305c716 * radix256 +
           0xbd0f5a95289354eb8e3fd9dd5fad2c3718efeb747ff51a4118e9834fc5e6c566) * radix256 +
         0xf34944e7c42699b64d411b5b212f9ebb39146614d527b01c75b53609fe050343) : ℤ),
    q :=
      -(((0x1c4a184 * radix256 +
            0xd29291220ef1fb9e911ada5bd3f07affd55f44dca6ab17d8cb12739898821ac9) * radix256 +
          0xc2de9048c944c7605a92d57c43137a0e4b3084e74de07ab1748f420f2807415a) : ℤ),
    nUb := (0x43f230efd9e90311d1d6f9f102c2688c1 : ℤ) },
  { k := 198, b := 675, Q := 693, N := 3,
    uLo :=
      0x800000000000000000000000000000000000000000000000c60000000000 * radix256 +
        0x1cc31fffffffffffffffffffffffe,
    uHi :=
      0x800000000000000000000000000000000000000000000000c60000000000 * radix256 +
        0x1cc32000000000000000000000003,
    w0 :=
      (((0x6005bc3 * radix256 +
           0x77788b4a68954f6d73edfdfed165b1c9e430fce557edf8c1a3f6132be64c438f) * radix256 +
         0xbdfd63c0f7ddf6156204a52f3b24c11e4b3fe84bf31cf5a8336fb95000fc92f9) : ℤ),
    w1 :=
      (((0x983120e * radix256 +
           0x73e8f8e05125d65cb68eea37331fa0a3e3fe27dc5ab2efc6ca02df5ed25f2b63) * radix256 +
         0x1c61576a4f2ca0609ccfb5c6bd33638595b40c74b870a444ce1b99a1e73dd0a) : ℤ),
    w2 :=
      (((0xdef5058 * radix256 +
           0x9a54005ab29e64b3d986e1bbfbe368badef445fab360fa6890e0d2d28c3739e3) * radix256 +
         0x7e1e404c3a6f447fdbdbd1dab31b2c5aadad8ceb6b1448cbde0a156364102a7c) : ℤ),
    w3 :=
      (((0x10d91a7c * radix256 +
           0x61798893dda214cd9e63408cf9e111cd5b865449d807c1ce771e81e28efe985c) * radix256 +
         0x4be35586b5b51c9dc94d514f80ef93d98bb8352309189a70941a50a40c819872) : ℤ),
    w4 :=
      (((0x6005bc3 * radix256 +
           0x77788b4a68954f6d73edfdfed165b1c9e430fce557dca7c35209ed8545cf4b82) * radix256 +
         0xeebaa65e5ab00bebd0dde1610cf954b0753bb51622307ab6d00c79bfb50e9a4f) : ℤ),
    q :=
      -(((0x382b64a * radix256 +
            0xfc706d95e89086ef42a0ec3861b9eed9ffcd2af710013411c38ae88e40ec7ef3) * radix256 +
          0x320c76a7a82230b43bea96e84f2bc15da37ebb35491c720f71aea9865da9b17) : ℤ),
    nUb := (0x49eaad07152dfa94800610f06aaac1e60 : ℤ) },
  { k := 199, b := 675, Q := 693, N := 3,
    uLo :=
      0x40000000000000000000000000000000000000000000000031c000000000 * radix256 +
        0x3a1b3ffffffffffffffffffffffe,
    uHi :=
      0x40000000000000000000000000000000000000000000000031c000000000 * radix256 +
        0x3a1b400000000000000000000003,
    w0 :=
      (((0xb1a65c * radix256 +
           0xb3d19dfb7feaf55a37a3d13ad603eb235fc8544d8322e38e517139ae1dc0458c) * radix256 +
         0x6fde202c3c96db7fb2719a710efe47c0911800fe1145acb65be9585d284bb65e) : ℤ),
    w1 :=
      (((0x119917f * radix256 +
           0xa123b408c5037b8c911b0814cbe038db7bbf1411b8412066e2370cb0e79a399d) * radix256 +
         0xc45a31fa8872743d502c60e352f01b8a3ac9745a9eb919aa46e0386e3eb79d55) : ℤ),
    w2 :=
      (((0x19c7d7c * radix256 +
           0x993b88da6e7e613a750bf8ed04504da436e51dc01523b2ecb72bf85de8b5c49b) * radix256 +
         0xed38fd03c4d76336b00c208faba8fae9809fd8bae2abd7b30ea14f65091f43dd) : ℤ),
    w3 :=
      (((0x1f2b9e7 * radix256 +
           0x5b985799195ce32da0a938a24bab84e86c27f2c7216a77e5f69410a9f85d478b) * radix256 +
         0x9e70e0a911d3bcbd6a1ac131de81ab89fc2838ca0e2d9d0fa7eedf9074b96797) : ℤ),
    w4 :=
      (((0xb1a65c * radix256 +
           0xb3d19dfb7feaf55a37a3d13ad603eb235fc8544d8321e342e91f87b33d8c011a) * radix256 +
         0xab70516767ce47b0fd9d9e564f3fa6cb04dac38f02f66bbb3f533abd67771926) : ℤ),
    q :=
      -(((0x67eb22 * radix256 +
            0xed52160d45188632597736d9f5dc4db81bf6bfc435e321715f888dbdb2013377) * radix256 +
          0x90d795046df27adf333fc8543cb1f76e92337353056a1121a1da464cd5c77b39) : ℤ),
    nUb := (0x4c91e19965a4a7566e14a1971b592dc48 : ℤ) },
  { k := 200, b := 675, Q := 693, N := 3,
    uLo :=
      0x2000000000000000000000000000000000000000000000000c8000000000 * radix256 +
        0x7561ffffffffffffffffffffffe,
    uHi :=
      0x2000000000000000000000000000000000000000000000000c8000000000 * radix256 +
        0x756200000000000000000000003,
    w0 :=
      -(((0x4090d51 * radix256 +
            0x3ac6ebe724269b0195501552f68ced7b59b442a8a38696def20b2313c5d95e4c) * radix256 +
          0xb206415814725d7e4827e22fe7892ce2e68e1d65ca91d8e07c8a10b4810e5711) : ℤ),
    w1 :=
      -(((0x6655945 * radix256 +
            0x543f4136f47f4c5718fa5472fe0c1745129e755adab9c9ff34399658a642f103) * radix256 +
          0x542c8805d351c2da17fc251aa8c90033f6a2d5572b95741b64eed644e843116c) : ℤ),
    w2 :=
      -(((0x95eac29 * radix256 +
            0xa3e414d15f012b81fa304ad060b5d7f3ccae71ef5e796a9521ed8cf7d70623a5) * radix256 +
          0x4e97c60ef3e3f378e364e6f223213d458434551491e32bb4ce987071f1975899) : ℤ),
    w3 :=
      -(((0xb5424c7 * radix256 +
            0xe421596c0333dce8cfc9a6447221de571e114c676a0526999a69224fc693ef6d) * radix256 +
          0xdc9f7d5b1f2bcc2b02a1305147c16e4b9294dc9cb9c7acbf3c74b31b1d2f86d5) : ℤ),
    w4 :=
      -(((0x4090d51 * radix256 +
            0x3ac6ebe724269b0195501552f68ced7b59b442a8a383adae6e13fa962bf824fb) * radix256 +
          0x8901121539f08ba0ea5cac040405335851d21acc7aaeeafd26c4d9066df752af) : ℤ),
    q :=
      (((0x25c4bf4 * radix256 +
           0x1978554fd058b15583aa3f20077f29c9b8ea32b239729640d20561955bfb7f0b) * radix256 +
         0xf92719f7211c709de66716ce18991b62752a862fb2929a7d80a97481e574e8da) : ℤ),
    nUb := (0x4f4de077d53283f860b09ade7b0080000 : ℤ) },
  { k := 201, b := 675, Q := 693, N := 3,
    uLo :=
      0x100000000000000000000000000000000000000000000000032400000000 * radix256 +
        0xed1dfffffffffffffffffffffe,
    uHi :=
      0x100000000000000000000000000000000000000000000000032400000000 * radix256 +
        0xed1e0000000000000000000003,
    w0 :=
      -(((0x1889c2b * radix256 +
            0xfa271858fa344f503c765cc5380e5f18d17514d3b932e999d84c59c27addf197) * radix256 +
          0x27ef92ece85dca525148c0cf6b2612a814b50e13a9bd87d0907ab82643a25e10) : ℤ),
    w1 :=
      -(((0x26e45ae * radix256 +
            0xec84ee2b5beef24ce1f14f529982ea1a83b0ddf6465c60b22a8ddf58849ef318) * radix256 +
          0x6f7625a555f063292d9ad2b882a4b1176dc581ec53f6288566741b966e24800f) : ℤ),
    w2 :=
      -(((0x38f9cbf * radix256 +
            0x72200c2634a8a6ee5adcb4f6688e9afc4f4efb6bafdc064511d0f0f4944bd2ca) * radix256 +
          0x805182339cfce263a2186a1cf9e147d79a2a28b415162c8bfcd336ea6f8e00c1) : ℤ),
    w3 :=
      -(((0x44e321c * radix256 +
            0x5b6917518398d74201f4358479b13d8543c3edccdc6998f337bb6990e968a7e2) * radix256 +
          0x7bacae120d0e30ee851386da7b14a768edb5e7c27742c41800439912e23fd058) : ℤ),
    w4 :=
      -(((0x1889c2b * radix256 +
            0xfa271858fa344f503c765cc5380e5f18d17514d3b9325bff2f4623757b40f37e) * radix256 +
          0xa30983a53b8c46738b9a9dcb749af856ff73c4a1f0bd31045e8bf839a0d757d2) : ℤ),
    q :=
      (((0xe5a982 * radix256 +
           0xf25dd5d261baa2fca57af28d61748b01b23bc9228d975b1e2868feac679631dd) * radix256 +
         0xbf6519028ad4ef0d9a1fe8fc6b7cac84fe93fc728a6db508356496c3ff842ece) : ℤ),
    nUb := (0x521f30b577dd14bb0d5050db8b0682a15 : ℤ) },
  { k := 202, b := 675, Q := 693, N := 3,
    uLo :=
      0x8000000000000000000000000000000000000000000000000ca00000000 * radix256 +
        0x1def5ffffffffffffffffffffe,
    uHi :=
      0x8000000000000000000000000000000000000000000000000ca00000000 * radix256 +
        0x1def6000000000000000000003,
    w0 :=
      (((0x45fb99b * radix256 +
           0xb7d78494a930f8cd2890bccf8c69d308f3129d83517136572784c29f64c9a987) * radix256 +
         0x30fa9215e60e2e4952d8266995a2953bd8fac4b1a5d44dd71a562ac72fba905d) : ℤ),
    w1 :=
      (((0x6eeb8e1 * radix256 +
           0x4519800c7c1a63dd6fa440eb5e0a285758d692a93bbc4b066e4a25e092ccb710) * radix256 +
         0x8951fc4802a4c925eded8157d9d8c3a22d8f713548b1fca36f34ca6ad382a226) : ℤ),
    w2 :=
      (((0xa27ebc7 * radix256 +
           0x620abcc735cef38d5bb220f39ae3f39769c5ff8b7e064d736d44d4f4d6af1383) * radix256 +
         0x6e48f7908421fd8d9ef364aa1e2fcd01de4e090251d7565c313220ad6085d2df) : ℤ),
    w3 :=
      (((0xc477730 * radix256 +
           0x4e3c21827dc6690d4a761851297be0829af59ccdc8591dda65ba197f55037437) * radix256 +
         0x283aa77b469413fc544d1b381e8933783b12c2e7b72c876686580989a2f853d4) : ℤ),
    w4 :=
      (((0x45fb99b * radix256 +
           0xb7d78494a930f8cd2890bccf8c69d308f3129d8351706c69a88834451c23c04a) * radix256 +
         0x3acc21d06196b05573093ff7bee21858cd2ce40f0a6a8e868eff5c5ed25039a3) : ℤ),
    q :=
      -(((0x28eff45 * radix256 +
            0x8d41fb77d2e96b104713841bd1a0554e65c3f525eae892eb51c06a568214a215) * radix256 +
          0x5a8fa5bfc31e82122a1f170d6db4d0e885deca613426fede70ac282b86130372) : ℤ),
    nUb := (0x55065c1fe9d8405be53c2bc861aa1e8a0 : ℤ) },
  { k := 203, b := 675, Q := 693, N := 3,
    uLo :=
      0x400000000000000000000000000000000000000000000000032c0000000 * radix256 +
        0x3c76bfffffffffffffffffffe,
    uHi :=
      0x400000000000000000000000000000000000000000000000032c0000000 * radix256 +
        0x3c76c00000000000000000003,
    w0 :=
      -(((0x4753541 * radix256 +
            0xb086bffe37b0c5e8ce9b9b97f7af4ec0ed3cfa21ba61e20e911d858e0da04900) * radix256 +
          0x99d6d19d9e7271bd3ef456a0826b545a1ad08040edde6b37cf0f8ce9ff2e2a02) : ℤ),
    w1 :=
      -(((0x710c59d * radix256 +
            0xc76dc1e9adedd8594c90b46f3d3c02ba9f278f770225032947949fe38779b26b) * radix256 +
          0x9a69b7823d8a7ceb62881a2ae725f6d648b7f71f48ce9d690ab9f7d2bcf3b1ff) : ℤ),
    w2 :=
      -(((0xa59cd91 * radix256 +
            0x19c74de8b4a44b38bd3789966e9ca941ede648551a70a208233cd500c3f57724) * radix256 +
          0x261f2d6fd2a9ac4d748fd113c64909667a83f45f7d7a2975ec552188d11a541a) : ℤ),
    w3 :=
      -(((0xc83c6a7 * radix256 +
            0x4b2fa4132e20e56cbdebca5acaef4023aa53a237bb63ecaa5e00c7df738c96eb) * radix256 +
          0x55d18267acc678190b9357558b901387017cda589b31b51934e77f7cde12f82c) : ℤ),
    w4 :=
      -(((0x4753541 * radix256 +
            0xb086bffe37b0c5e8ce9b9b97f7af4ec0ed3cfa21ba617b27ec9380c4fc3d8cf0) * radix256 +
          0x6894f62975edb0b9ce390993d47ca8dcba3d30c15f21940c3bbc0f097e0503d8) : ℤ),
    q :=
      (((0x29b905c * radix256 +
           0x16e701eb763d12707df518d7458cb3f9b1ea95554813c9e5055185466fe8d371) * radix256 +
         0x9cdceaf1b727568b2bba28d0107c6c3f6047a432962baa31b46f092321260052) : ℤ),
    nUb := (0x5803ef49d746c8e91e58036e7871a3f83 : ℤ) },
  { k := 204, b := 675, Q := 693, N := 3,
    uLo :=
      0x20000000000000000000000000000000000000000000000000cc0000000 * radix256 +
        0x7a1efffffffffffffffffffe,
    uHi :=
      0x20000000000000000000000000000000000000000000000000cc0000000 * radix256 +
        0x7a1f00000000000000000003,
    w0 :=
      -(((0x2b6dbde * radix256 +
            0x7b548279e967d41e4361e3a611b7af2e69405dc6fb42d219f8af898a3b0068cf) * radix256 +
          0x52a91dbb3621d3929c49d30f0a74bafad84a174f9f0e7b3ef43bd775f3b604c6) : ℤ),
    w1 :=
      -(((0x44d5343 * radix256 +
            0xfb04ebbd2dffd8eb5530f8b10c1221cf77c6c12ae5f970f3102c6da0620bcf0) * radix256 +
          0x122b87231f6aa43ebe65c47b23dcbc62fb926320297a0587d8702cdeb4468505) : ℤ),
    w2 :=
      -(((0x64d698d * radix256 +
            0x9fc9e4595498b77902fb7e17c2044168b5e0fe79c5c2e16ebc3067dbb6d11111) * radix256 +
          0x85a2d53cb102c304f56885921671c78b123cde694d617b6d9efc1385cedab52b) : ℤ),
    w3 :=
      -(((0x79eb727 * radix256 +
            0xc769910d667fa87bd9b3db2e561b1d29fb3b96c19466daf4739d3dfe94430a98) * radix256 +
          0x643296cda0b405b7b078454bc91c454525a801fedac21b63386ff0711c95dc5e) : ℤ),
    w4 :=
      -(((0x2b6dbde * radix256 +
            0x7b548279e967d41e4361e3a611b7af2e69405dc6fb42b2c637479468abc66328) * radix256 +
          0xc81163b4edb381bde10fdef3d520e2cc36bee6f87ae82f8dbd95aeef8f286205) : ℤ),
    q :=
      (((0x1967764 * radix256 +
           0x945bcc41e978297071f12be4ff0972ee8e3c0e4bb335729a93e2ad6a49d57252) * radix256 +
         0x97b349b04d85f1eb9f6de830711f9e19369971cd9d37952290738242b72e7ad9) : ℤ),
    nUb := (0x5b1879959eefc73721d40b2d7e9fa3000 : ℤ) },
  { k := 205, b := 675, Q := 693, N := 3,
    uLo :=
      0x10000000000000000000000000000000000000000000000000334000000 * radix256 +
        0xf6a3ffffffffffffffffffe,
    uHi :=
      0x10000000000000000000000000000000000000000000000000334000000 * radix256 +
        0xf6a40000000000000000003,
    w0 :=
      (((0x70d04e * radix256 +
           0x6dbfd01530137c8b455be7f5a0b5f24b6100a4ab13108b28b8278db54ba4e1b6) * radix256 +
         0xcee0404a17cd418899aa8e7b9ec83c03449a5fd9677d1845dd58dab12067a6) : ℤ),
    w1 :=
      (((0xb2ce33 * radix256 +
           0xdd2817704b2671445fe9225fa1df28014142565669bf0ff94eac57939af2cfde) * radix256 +
         0x617098f1647a620e2c16a4422170818ed209848309c691eaf3f78ad84913ba61) : ℤ),
    w2 :=
      (((0x105f1fe * radix256 +
           0xa6b45c360f1dd4503d519ee04804fc7c0e671d62d7a13a9aec379c6e5da3ed18) * radix256 +
         0x5e1f25aae7d5b4c560da5d456f4c08472079ed92e0482ec1b6f3c92aff42d7a7) : ℤ),
    w3 :=
      (((0x13cb545 * radix256 +
           0x2ce507711a1d6d51b0492416b8d176f0b2d9315687f2a97b28dfcf0818739668) * radix256 +
         0x3d5457587cac8e3537972b32e6fccb751cfc1d7d954015ddacb0121a7971550e) : ℤ),
    w4 :=
      (((0x70d04e * radix256 +
           0x6dbfd01530137c8b455be7f5a0b5f24b6100a4ab1310889db241641f2a0b7339) * radix256 +
         0x5391b1508d11b49e0d11c2874dbe80891ef2d0655d63651eb42b00a615a77cb0) : ℤ),
    q :=
      -(((0x41fde5 * radix256 +
            0x6f68475b1b12f4b91a8d3a6a012935b5e041b1ab56b08835421060b8e8c56631) * radix256 +
          0x8666e126bf36163919bf54b7f75fd4e3db2999e3f6fe93e7ff600d15267a25fb) : ℤ),
    nUb := (0x5e448d40100b7e500fc3e972e348785d8 : ℤ) },
  { k := 206, b := 675, Q := 693, N := 3,
    uLo :=
      0x80000000000000000000000000000000000000000000000000ce000000 * radix256 +
        0x1f219fffffffffffffffffe,
    uHi :=
      0x80000000000000000000000000000000000000000000000000ce000000 * radix256 +
        0x1f21a000000000000000003,
    w0 :=
      (((0x1d0f78e * radix256 +
           0xa4000ece3e512ce434fb93ec67351cacee01033fc92b1ada259d8c61e33fa9ec) * radix256 +
         0xaf604f815a591c1bce4c250ada555d8007de8dd5fc4c90e59cd6e2004ffcf917) : ℤ),
    w1 :=
      (((0x2e0f48d * radix256 +
           0xf6e41b40094b369fda3439957bbab6c7eddbc9b961e21da253efd5b462d004b2) * radix256 +
         0x4cd62e495a56c76ed5c08094c193463e0070d7ba03d6086074a419a0c35a86ac) : ℤ),
    w2 :=
      (((0x4379eb7 * radix256 +
           0x815a7217fee8c2a256f8d43d503292924a1ae703ca44f1d6653eb313164e5097) * radix256 +
         0x786c6c3cd2065f8cd17d1a9d7be981d273fe0d06b6558a0a80135e2670d2bd88) : ℤ),
    w3 :=
      (((0x51953d3 * radix256 +
           0xf503af0048e9f3d9114e22049f12268338b0ff891988a39c56a661411f66bde9) * radix256 +
         0x3317cafbc00f4811b06571aa9e305edbf3907701fa75a59fdc3bcecd0ceeb419) : ℤ),
    w4 :=
      (((0x1d0f78e * radix256 +
           0xa4000ece3e512ce434fb93ec67351cacee01033fc92b159c8924114af02b4de8) * radix256 +
         0xad141bd9fe9ebaf51eb2943d6972e9a9a2277a502fac7052980d2967ce6c83e3) : ℤ),
    q :=
      -(((0x10ffcff * radix256 +
            0x52e40c71cafa09bba538a5a914859a1affdac67998bb2e21aaf7e13f381839f6) * radix256 +
          0x1c15a197f9efa06f65f5e450b61169b87303569bf3a4abf8bd5b552e922d1705) : ℤ),
    nUb := (0x6188bf6b4349dc36069a95764aa2b2fe0 : ℤ) },
  { k := 207, b := 675, Q := 693, N := 3,
    uLo :=
      0x4000000000000000000000000000000000000000000000000033c00000 * radix256 +
        0x3ede3ffffffffffffffffe,
    uHi :=
      0x4000000000000000000000000000000000000000000000000033c00000 * radix256 +
        0x3ede400000000000000003,
    w0 :=
      (((0x52f401 * radix256 +
           0x822908432da53773e979e040541831a64a47036de1ea3bfdd9327a951e87669) * radix256 +
         0xe5853da274ee1d3d3d996bf1a0798cd8ace3e248b24abacf63b28f9182b7d562) : ℤ),
    w1 :=
      (((0x837a45 * radix256 +
           0x2236d25cc835c8ff6c20394607318fd747ca0339881d887fe1bd7f2065508916) * radix256 +
         0x94b639ed92b62fd8f2cb8df3cd62a41f4895d48bfd4da7a35b3cb7ed504335c8) : ℤ),
    w2 :=
      (((0xc09c79 * radix256 +
           0x710d3b1a3164130e0a3fc20ec03b5afb2329e5b17b4ad3537274c0a7402148b1) * radix256 +
         0xe428e900b0a03db3ece0e7ab1b30aebdb69e79043cbe81b8a79e1ffd712a96d7) : ℤ),
    w3 :=
      (((0xe8e100 * radix256 +
           0x1ccdfca1f5d97ff5da51be4370d19f000c1135c53b01ba47d9b8ec14757a62cc) * radix256 +
         0xca12cc5b9c16a3f1bcc164d3673593721bd6dda5764687f9a303872689165926) : ℤ),
    w4 :=
      (((0x52f401 * radix256 +
           0x822908432da53773e979e040541831a64a47036de1ea348307f435283495ad7) * radix256 +
         0x189e5ab00dc30f62860dc167c13dcec419cf2de85d0031994db5decf6dfaf041) : ℤ),
    q :=
      -(((0x308644 * radix256 +
            0x1a1441d8955b75882d889b4201f00cbce3259302a9ff446db8bc3a32ee9c1e09) * radix256 +
          0xd51d176c4389262272db243bfaac63e0d7054d6ad6585345d585af6be4344fb7) : ℤ),
    nUb := (0x64e5a8298f34fd50dd89960f222c76a36 : ℤ) },
  { k := 208, b := 675, Q := 693, N := 3,
    uLo :=
      0x200000000000000000000000000000000000000000000000000d000000 * radix256 +
        0x7ef3ffffffffffffffffe,
    uHi :=
      0x200000000000000000000000000000000000000000000000000d000000 * radix256 +
        0x7ef400000000000000003,
    w0 :=
      (((0x1194902 * radix256 +
           0xfdccc47b3e4681cbfb84c65956219dc80e992456c5e3be5f9a9c067f8854fa1c) * radix256 +
         0xbdac1afb8017b03e6d84141c08ed806f40ecfc1a8894833761759369373c6ebb) : ℤ),
    w1 :=
      (((0x1bdd395 * radix256 +
           0x4ee39229a0bd384c9b8ea9ac6c148e9bcfef921c35a4d1879ec29a9d8c91c133) * radix256 +
         0x7eaa919e0c5811c850ace24cb6a5268dc3f2817ffbb9bb909ec3930057f0bf82) : ℤ),
    w2 :=
      (((0x28d1fbf * radix256 +
           0x5028dd626a2f0261b47c679cdf1b050e85a60eb262a6d40b447dea549f57e540) * radix256 +
         0xd70d08acc2404847295bdf6b93adbe5699f979082bbdee1999bc9116e9e59d18) : ℤ),
    w3 :=
      (((0x315aada * radix256 +
           0x77902f82b95aefb45286d5d4128e6478f7f8d7d130f8a11e9f399c4eb0268d10) * radix256 +
         0xb4567682224f300763972fb6344ca28b0f9fd667d6b2aa0e43346e82c4bf215e) : ℤ),
    w4 :=
      (((0x1194902 * radix256 +
           0xfdccc47b3e4681cbfb84c65956219dc80e992456c5e3bd94b31662d23e9def37) * radix256 +
         0xf5b910eda532a6096d31e1945c067ec0e99d6fb7e26af47b552a9b7e7b9968c7) : ℤ),
    q :=
      -(((0xa48a92 * radix256 +
            0x5116cdae6276b680a009e35315f2f0d3c1566dc56fc1b62aaf2e6855924a878e) * radix256 +
          0xe94dfc412423f73cfdcbbdb40a355504d5ececb6ce66ce1ba03644ff47fba62) : ℤ),
    nUb := (0x685be288981207e000c23c77874000000 : ℤ) }
]

private lemma certs_179_208_ok :
    checkFiveDBatch 179 208 certs_179_208 = true := by
  decide +kernel

/-- For $179 \le k \le 208$, $n \ge k + 1$, $P(L_n^{(k)}) \le 7$, and
$n < 8.5 \cdot 10^{20} k^7 (\log k)^3$, we have $n \le 620$. -/
theorem smallK_179_to_208_le_620 {k n : ℕ} (hk_lo : 179 ≤ k) (hk_hi : k ≤ 208)
    (hn : k + 1 ≤ n) (hp : largestPrimeFactorNat (genLucasNat k n) ≤ 7)
    (hn_ub : (n : ℝ) < 8.5e20 * (k : ℝ) ^ 7 * Real.log k ^ 3) : n ≤ 620 :=
  smallK_range_le_620_of_batch 179 208 certs_179_208
    certs_179_208_ok hk_lo hk_hi hn hp hn_ub

end Papers.arxiv_2311_13047
