FROM rust:1-slim AS builder
WORKDIR /src
COPY Cargo.toml ./
COPY src ./src
RUN cargo build --release

FROM python:3-slim
ENV PYTHONUNBUFFERED=1
WORKDIR /app
COPY --from=builder /src/target/release/libgarry_drawing_guard.so /app/target/release/
COPY examples/drawing_guard_demo.py /app/examples/drawing_guard_demo.py
CMD ["python3", "examples/drawing_guard_demo.py"]