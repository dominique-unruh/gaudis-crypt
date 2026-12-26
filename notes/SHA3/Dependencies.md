# SHA-3: dependency graph

The files of the development in dependency order, each with the files it `require`s:

```
proof/Common.ec                        <- 
proof/Indifferentiability.eca          <- 
proof/OptionIndifferentiability.eca    <- 
proof/IRO.eca                          <- 
proof/smart_counter/SLCommon.ec        <- Common.ec, Indifferentiability.eca
proof/smart_counter/ConcreteF.eca      <- Common.ec, SLCommon.ec
proof/smart_counter/Handle.eca         <- Common.ec, ConcreteF.eca, SLCommon.ec
proof/smart_counter/Gcol.eca           <- Common.ec, Handle.eca, SLCommon.ec
proof/smart_counter/Gext.eca           <- Common.ec, Gcol.eca, SLCommon.ec
proof/smart_counter/Gconcl.ec          <- Common.ec, Gext.eca, SLCommon.ec
proof/BlockSponge.ec                   <- Common.ec, Gconcl.ec, IRO.eca, Indifferentiability.eca, SLCommon.ec
proof/smart_counter/Gconcl_list.ec     <- BlockSponge.ec, Common.ec, Gconcl.ec, Handle.eca, SLCommon.ec
proof/Sponge.ec                        <- BlockSponge.ec, Common.ec, IRO.eca
proof/SHA3Indiff.ec                    <- BlockSponge.ec, Common.ec, Gconcl_list.ec, SLCommon.ec, Sponge.ec
proof/SHA3_OIndiff.ec                  <- BlockSponge.ec, Common.ec, Gconcl_list.ec, OptionIndifferentiability.eca, SHA3Indiff.ec, SLCommon.ec, Sponge.ec
proof/SecureHash.eca                   <- OptionIndifferentiability.eca
proof/SecureRO.eca                     <- 
proof/SecureORO.eca                    <- 
proof/IndifRO_is_secure.ec             <- Indifferentiability.eca, SecureRO.eca
proof/SHA3Security.ec                  <- Common.ec, IndifRO_is_secure.ec, SHA3Indiff.ec, SLCommon.ec, Sponge.ec
proof/SHA3OSecurity.ec                 <- Common.ec, SHA3_OIndiff.ec, SLCommon.ec, SecureHash.eca, SecureORO.eca, Sponge.ec
```

EasyCrypt standard-library theories `require`d directly:

`AdvAbsVal`, `AllCore`, `BitEncoding`, `BitWord`, `Bool`, `Core`, `DBool`, `DList`, `DProd`, `Dexcepted`, `Distr`, `FMap`, `FSet`, `FelTactic`, `FinType`, `Int`, `IntDiv`, `List`, `Monoid`, `Mu_mem`, `PROM`, `PRP`, `Real`, `Ring`, `StdBigop`, `StdOrder`, `StdRing`, `Strong_RP_RF`

## Non-local clones and nested theories

The 21 security files contain 36 non-local clone commands. Each row gives the
enclosing theory and the names introduced there. The three included copies of
`Indifferentiability` and the inclusion of `EagerCore` have no child name.
The separate nested theories are `SLCommon.Prefix` and `Sponge.HybridIRO`.

| Enclosing theory | Source theory → name in the port |
| --- | --- |
| `Common` | `BitWord` → `Capacity`, `Block` · `PRP` → `PRPt` · `PRPt.StrongPRP` → `PRPSec` · `PRPt.RP` → `Perm` |
| `SLCommon` | `Indifferentiability` included · `Tuple` → `TupleBl` · `FullRO` → `F` · `DProd.ProdSampling` → `Sample2` |
| `Handle` | `FullRO` → `ROhandle` · `ConcreteF` → `ConcreteF1` |
| `Gcol` | `Handle` → `Handle0` |
| `Gext` | `Gcol` → `Gcol0` · `ROhandle.FullEager.EagerCore` included |
| `BlockSponge` | `Indifferentiability` included · `IRO` → `BIRO` |
| `Gconcl_list` | `Handle` → `Handle0` · `IRO` → `BIRO2` · `SLCommon.F` → `F2` |
| `Sponge` | `Indifferentiability` included · `IRO` → `BIRO` |
| `Sponge.HybridIRO` | `Program` → `Prog` |
| `SHA3_OIndiff` | `OptionIndifferentiability` → `OIndif` |
| `SecureHash` | `OptionIndifferentiability` → `OIndif` |
| `SecureRO`, `SecureORO` | `FullRO` → `RO` in each |
| `IndifRO_is_secure` | `SecureRO` → `SRO` · `Indifferentiability` → `Indiff0` |
| `SHA3Security` | `IndifRO_is_secure` → `S` · `Program` → `Preimage.Prog`, `SecondPreimage.Prog2`, `Collision.Prog3` |
| `SHA3OSecurity` | `SecureORO` → `SORO` · `SecureHash` → `SH` · `Program` → `PBool` · `FullRO` → `Eager` |

Gaudí uses `clone` for 31 of these edges. Four stateless library instantiations
use the library's parameterized definitions under the source names
`Capacity`, `Block`, `TupleBl` and `Sample2`. In Gaudí's PROM library,
`EagerCore` is a section of `FullEager`. `Gext` exports its procedures from the
existing `ROhandle` and supplies the losslessness proof where it uses the lemma.

The game hops through `Gext.Real_G2` share `Gext.Gcol0.Handle0`. The copy
`Gconcl_list.Handle0` owns different maps, including those of its nested
`ConcreteF1` and `ROhandle`. The restrictions inherited from `Gconcl.Real_Ideal`
refer to the first copy. [CloneSectionsTest](../../GaudisCrypt/Examples/SHA3/CloneSectionsTest.lean)
checks both paths and the counters of repeated security-theory clones.

Local clones still follow the conventions in [E13](Exceptions.md#e13--freshness-of-the-local-clone-in-gconcl).
