# Cryptographic Timestamp Proof — paper_dual-mean-value-conjecture (v2-expanded)

This document certifies the exact cryptographic SHA-256 fingerprint(s) of the artifact(s) listed below
at the stated UTC time(s), using zero-trust, independently verifiable third-party timestamping protocols.
Only 32-byte SHA-256 hashes left the author's workstation to obtain these proofs.

## Timestamp Status at a Glance
- **Certified Artifact / Version:** `paper_dual-mean-value-conjecture (v2-expanded)`
- **Proof Package Generated:** `2026-12-22 20:49:35 UTC`
- **Manifest (`SHA256SUMS.txt`) SHA-256:** `8d354079255e5a47de78663dfb2aa72932e2cd4257b30d267c2022080b14c1ad`
- **RFC 3161 Trusted Timestamp (Instant UTC):** **VERIFIED — 2026-12-22 20:49:29 UTC** (signed by DigiCert, serial `0x83D540A518760B2F8758F11758642869`; verified locally with OpenSSL against system CA root bundle)
- **OpenTimestamps (Bitcoin Blockchain):** **Pending Bitcoin confirmation — submitted 2026-12-22 20:49 UTC** (4 public Bitcoin calendar(s) committed; Bitcoin block inclusion typically completes in 1–2 hours; not yet Bitcoin-confirmed)

## Certified Files & Exact SHA-256 Fingerprints
| File | Size (bytes) | SHA-256 |
|---|---:|---|
| `asymptotic_dual_smale_constant_1_expanded_v2.pdf` | 679,016 | `25efc922c558326434d8aa1ac4fa04671ce2cdb8beda064613c677684967e30c` |
| `asymptotic_dual_smale_constant_1_expanded_v2.tex` | 165,340 | `abde275bd27aca46aca08a19d134065896c74577a619b67415476058c740d953` |
| `asymptotic_dual_smale_constant_1_expanded_v2_source.zip` | 55,869 | `ae988b6989df4999d9c0027a9b93f370d79cf07e1d9e4f25739a920175a0d723` |

## Cryptographic Proof Files in This Folder
- **RFC 3161 (`.tsr`):** `SHA256SUMS.txt.tsr` certifies `SHA256SUMS.txt` (SHA-256 `8d354079255e5a47de78663dfb2aa72932e2cd4257b30d267c2022080b14c1ad`) at **`2026-12-22 20:49:29 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **RFC 3161 (`.tsr`):** `asymptotic_dual_smale_constant_1_expanded_v2.pdf.tsr` certifies `asymptotic_dual_smale_constant_1_expanded_v2.pdf` (SHA-256 `25efc922c558326434d8aa1ac4fa04671ce2cdb8beda064613c677684967e30c`) at **`2026-12-22 20:49:29 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **OpenTimestamps (`.ots`):** `SHA256SUMS.txt.ots` certifies `SHA256SUMS.txt` (SHA-256 `8d354079255e5a47de78663dfb2aa72932e2cd4257b30d267c2022080b14c1ad`) — **Pending Bitcoin confirmation — submitted 2026-12-22 20:49 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).
- **OpenTimestamps (`.ots`):** `asymptotic_dual_smale_constant_1_expanded_v2.pdf.ots` certifies `asymptotic_dual_smale_constant_1_expanded_v2.pdf` (SHA-256 `25efc922c558326434d8aa1ac4fa04671ce2cdb8beda064613c677684967e30c`) — **Pending Bitcoin confirmation — submitted 2026-12-22 20:49 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).

## Public Links & Third-Party Web Archives
- **Zenodo:** https://doi.org/10.5281/zenodo.25542526
- **GitHub:** https://github.com/david44hello/paper_dual-mean-value-conjecture/tree/v2
- **Wayback Machine** (`https://doi.org/10.5281/zenodo.25542526`): `unavailable` (Best-effort ping did not complete within 6s (TimeoutError: The read operation timed out))
- **Wayback Machine** (`https://github.com/david44hello/paper_dual-mean-value-conjecture/tree/v2`): `rate_limited` (Best-effort ping returned HTTP 429 (non-fatal))
- **Software Heritage** (`https://github.com/david44hello/paper_dual-mean-value-conjecture`): `accepted` -> https://archive.softwareheritage.org/browse/origin/directory/?origin_url=https%3A%2F%2Fgithub.com%2Fdavid44hello%2Fpaper_dual-mean-value-conjecture (Save request status: accepted)

## How Anyone Can Independently Verify This Proof

1. **Check that the artifact files match the signed manifest:**
   ```bash
   sha256sum -c SHA256SUMS.txt
   ```
2. **Verify the OpenTimestamps Bitcoin proof (no installation required):**
   - Drag and drop `SHA256SUMS.txt` and `SHA256SUMS.txt.ots` onto **https://opentimestamps.org**
   - Or drag and drop `asymptotic_dual_smale_constant_1_expanded_v2.pdf` and `asymptotic_dual_smale_constant_1_expanded_v2.pdf.ots` directly onto **https://opentimestamps.org**
   - Or from the command line (`opentimestamps-client`):
     ```bash
     ots verify SHA256SUMS.txt.ots
     ```
3. **Verify the instant RFC 3161 UTC timestamp with standard OpenSSL:**
   ```bash
   openssl ts -verify -in SHA256SUMS.txt.tsr -data SHA256SUMS.txt -CAfile /etc/ssl/certs/ca-certificates.crt
   openssl ts -reply -in SHA256SUMS.txt.tsr -text
   ```
