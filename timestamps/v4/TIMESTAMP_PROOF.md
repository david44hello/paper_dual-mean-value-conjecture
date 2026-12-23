# Cryptographic Timestamp Proof — paper_dual-mean-value-conjecture (v4)

This document certifies the exact cryptographic SHA-256 fingerprint(s) of the artifact(s) listed below
at the stated UTC time(s), using zero-trust, independently verifiable third-party timestamping protocols.
Only 32-byte SHA-256 hashes left the author's workstation to obtain these proofs.

## Timestamp Status at a Glance
- **Certified Artifact / Version:** `paper_dual-mean-value-conjecture (v4)`
- **Proof Package Generated:** `2026-12-23 21:40:20 UTC`
- **Manifest (`SHA256SUMS.txt`) SHA-256:** `be1a99b0309652641e190a1da7176b9fceda93ea6a6c7bdab073c2e0982c941a`
- **RFC 3161 Trusted Timestamp (Instant UTC):** **VERIFIED — 2026-12-23 21:40:18 UTC** (signed by DigiCert, serial `0x5722B3B7E5A01F7A995296A10256B93C`; verified locally with OpenSSL against system CA root bundle)
- **OpenTimestamps (Bitcoin Blockchain):** **Pending Bitcoin confirmation — submitted 2026-12-23 21:40 UTC** (4 public Bitcoin calendar(s) committed; Bitcoin block inclusion typically completes in 1–2 hours; not yet Bitcoin-confirmed)

## Certified Files & Exact SHA-256 Fingerprints
| File | Size (bytes) | SHA-256 |
|---|---:|---|
| `asymptotic_dual_smale_constant_1_v4.pdf` | 604,379 | `014f29138ef9ab506e933a899605bf48fb1ce828bd06e5f617cdc57e912e2e02` |
| `asymptotic_dual_smale_constant_1_v4.tex` | 132,178 | `44ea8cb92bfb3442f18585d4d94580d318ab24cf8b2061b284c9adbd7e060ea6` |
| `asymptotic_dual_smale_constant_1_v4_source.zip` | 45,421 | `9bcdba29c99068efaca9fd7392b812f586814e091d4a9f05a03bebb165dd78b1` |

## Cryptographic Proof Files in This Folder
- **RFC 3161 (`.tsr`):** `SHA256SUMS.txt.tsr` certifies `SHA256SUMS.txt` (SHA-256 `be1a99b0309652641e190a1da7176b9fceda93ea6a6c7bdab073c2e0982c941a`) at **`2026-12-23 21:40:18 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **RFC 3161 (`.tsr`):** `asymptotic_dual_smale_constant_1_v4.pdf.tsr` certifies `asymptotic_dual_smale_constant_1_v4.pdf` (SHA-256 `014f29138ef9ab506e933a899605bf48fb1ce828bd06e5f617cdc57e912e2e02`) at **`2026-12-23 21:40:18 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **OpenTimestamps (`.ots`):** `SHA256SUMS.txt.ots` certifies `SHA256SUMS.txt` (SHA-256 `be1a99b0309652641e190a1da7176b9fceda93ea6a6c7bdab073c2e0982c941a`) — **Pending Bitcoin confirmation — submitted 2026-12-23 21:40 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).
- **OpenTimestamps (`.ots`):** `asymptotic_dual_smale_constant_1_v4.pdf.ots` certifies `asymptotic_dual_smale_constant_1_v4.pdf` (SHA-256 `014f29138ef9ab506e933a899605bf48fb1ce828bd06e5f617cdc57e912e2e02`) — **Pending Bitcoin confirmation — submitted 2026-12-23 21:40 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).

## Public Links & Third-Party Web Archives
- **Zenodo:** https://doi.org/10.5281/zenodo.25581500
- **GitHub:** https://github.com/david44hello/paper_dual-mean-value-conjecture/tree/v4
- **Wayback Machine** (`https://doi.org/10.5281/zenodo.25581500`): `http_520` (Best-effort ping returned HTTP 520 (non-fatal))
- **Wayback Machine** (`https://github.com/david44hello/paper_dual-mean-value-conjecture/tree/v4`): `http_520` (Best-effort ping returned HTTP 520 (non-fatal))
- **Software Heritage** (`https://github.com/david44hello/paper_dual-mean-value-conjecture`): `accepted` -> https://archive.softwareheritage.org/browse/origin/directory/?origin_url=https%3A%2F%2Fgithub.com%2Fdavid44hello%2Fpaper_dual-mean-value-conjecture (Save request status: accepted)

## How Anyone Can Independently Verify This Proof

1. **Check that the artifact files match the signed manifest:**
   ```bash
   sha256sum -c SHA256SUMS.txt
   ```
2. **Verify the OpenTimestamps Bitcoin proof (no installation required):**
   - Drag and drop `SHA256SUMS.txt` and `SHA256SUMS.txt.ots` onto **https://opentimestamps.org**
   - Or drag and drop `asymptotic_dual_smale_constant_1_v4.pdf` and `asymptotic_dual_smale_constant_1_v4.pdf.ots` directly onto **https://opentimestamps.org**
   - Or from the command line (`opentimestamps-client`):
     ```bash
     ots verify SHA256SUMS.txt.ots
     ```
3. **Verify the instant RFC 3161 UTC timestamp with standard OpenSSL:**
   ```bash
   openssl ts -verify -in SHA256SUMS.txt.tsr -data SHA256SUMS.txt -CAfile /etc/ssl/certs/ca-certificates.crt
   openssl ts -reply -in SHA256SUMS.txt.tsr -text
   ```
